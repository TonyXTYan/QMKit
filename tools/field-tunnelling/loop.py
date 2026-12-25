"""One loop for a particle phi meeting thin walls, our own numbers for eq. (22) of arXiv:2406.18086. Units m = 1.
Pi = -mu^2 G_phi[U] G_Phi (Euclidean), delta T = -(i/2p) <psi-|Pi|psi+>.  All results per mu^2."""
import numpy as np
from numpy.polynomial.legendre import leggauss
pi=np.pi
def tree(p,lam):
    T=1/(1+1j*lam/(2*p)); return T,T-1
def nodes(n,s):                       # 0..inf
    x,w=leggauss(n); x=(x+1)/2; w=w/2
    return s*x/(1-x), w*s/(1-x)**2
def I(a,b,al):
    """int int over z,z'>0 of e^{-a z - b z'} e^{-al|z-z'|}"""
    return (1/(a+al)+1/(b+al))/(a+b)
def J(a,b,al): return 1/((a+al)*(b+al))   # z>0, z'<0
def vertex(p,lam,M,m=1.,x=None,nk=48,nw=64,order=None):
    """<psi-|Pi|psi+> and <psi+|Pi|psi+> / mu^2, loop round the wall. order=1: first order in lam with plane waves"""
    E=np.hypot(p,m)
    if x is None: x=m/(m+M)
    T,R=tree(p,lam) if order is None else (1,0)
    k,wk=nodes(nk,1.); w,ww=nodes(nw,1.); w=np.concatenate([w,-w]); ww=np.concatenate([ww,ww])
    K,W=np.meshgrid(k,w,indexing='ij'); wt=np.outer(wk*k/(2*pi),ww/(2*pi))
    be=np.sqrt(m*m+K*K-(x*E+1j*W)**2+0j); al=np.sqrt(M*M+K*K-((1-x)*E-1j*W)**2+0j)
    den=lam/(2*be*(2*be+lam)) if order is None else lam/(4*be*be)
    f=wt*den/(2*al)                      # Pi = +mu^2 * sum f e^{-al|z-z'|-be(|z|+|z'|)}
    ip=1j*p
    # psi+ : z<0: e^{ipz}+R e^{-ipz}; z>0: T e^{ipz}.  In |z|: left: e^{-ip|z|}+R e^{ip|z|}; right T e^{ip|z|}
    L=[(1,-ip),(R,ip)]; Rr=[(T,ip)]
    def ov(A_r,A_l,B_r,B_l):
        s=0
        for c,e in A_r:
            for d,g in B_r: s=s+c*d*I(be-e,be-g,al)
            for d,g in B_l: s=s+c*d*J(be-e,be-g,al)
        for c,e in A_l:
            for d,g in B_l: s=s+c*d*I(be-e,be-g,al)
            for d,g in B_r: s=s+c*d*J(be-e,be-g,al)
        return np.sum(f*s)
    # psi-(z)=psi+(-z)
    return ov(L,Rr,Rr,L), ov(Rr,L,Rr,L)
def D(s,M,m=1.):
    x,w=leggauss(200); x=(x+1)/2; w=w/2
    return x,w,x*m*m+(1-x)*M*M-x*(1-x)*s
def gamma0(M,m=1.):
    x,w,d=D(m*m,M,m); return np.sum(w*x/d)/(16*pi**2)
def triangle(q2,M,m=1.):
    """covariant vertex loop on shell at momentum transfer q^2=-Q2 by Feynman parameters; two phi lines, one Phi."""
    # int 2-simplex: x1+x2=y on phi lines, 1-y on Phi: Delta=y^2 m^2 -x1 x2 q^2 + (1-y) M^2 (on shell)
    x,w=leggauss(80); x=(x+1)/2; w=w/2
    Y,V=np.meshgrid(x,x,indexing='ij'); W=np.outer(w,w)
    d=Y*Y*m*m-V*(1-V)*Y*Y*q2+(1-Y)*M*M
    return np.sum(W*Y/d)/(16*pi**2)
def self_R(s,M,m=1.):
    x,w,d=D(m*m,M,m); ds=x*m*m+(1-x)*M*M-x*(1-x)*s
    return -(np.sum(w*(-np.log(ds/d)))-(s-m*m)*np.sum(w*x*(1-x)/d))/(16*pi**2)
def selfpart(p,lam,M,m=1.):
    """free self-energy, on-shell subtracted, on the lines between two meetings with the wall"""
    T,R=tree(p,lam)
    q,wq=nodes(200,2.)
    v=np.array([self_R(m*m+p*p-a*a,M,m)/(p*p-a*a)**2 for a in q])
    S=2*np.sum(wq*v)/(2*pi)
    return lam**2*T*T*S
def tadpole(p,lam,M,m=1.):
    T,R=tree(p,lam)
    k,wk=nodes(200,1.); be=np.sqrt(m*m+k*k); wt=wk*k*k/(2*pi**2)
    # Delta(y)=-sum wt lam/(2be(2be+lam)) e^{-2be|y|} + delta(y) sum wt lam/(4 be^3); dU(z)= -(mu^2/2) int e^{-M|z-y|}/2M Delta
    # overlap with F(z)=psi-psi+ (z) even: z>0: T e^{ipz}(e^{-ipz}+R e^{ipz}) = T+TR e^{2ipz}
    def H(s): # int dz over all e^{-s... }: conv of e^{-M|z|}/2M with F at y
        return None
    # G(y)=int dz e^{-M|z-y|}/(2M) F(z); F even with comps c e^{-s|z|}: s=0 and -2ip
    # for y>=0: G=(c/2M)[ e^{-My}/(M+s) + (e^{-sy}-e^{-My})/(M-s) + e^{-sy}/(M+s) ]
    a=lam/(2*be*(2*be+lam)); out=[]
    for comps in ([(T,0),(T*R,-2j*p)],[( (T*T+R*R)/2,-2j*p),(.5,2j*p),(R,0)]):
        s_=0
        for c,s in comps:
            g0=(c/(2*M))*(2/(M+s))
            b=2*be
            gi=2*(c/(2*M))*((1/(b+M))/(M+s)+(1/(b+s)-1/(b+M))/(M-s)+(1/(b+s))/(M+s))
            s_+=np.sum(wt*(-a*gi+lam/(4*be**3)*g0))
        out.append(-s_/2)
    return out
if __name__=="__main__":
    print("route independence"); 
    for x in (.3,.5,.6): print(x,vertex(.8,3.,1.,x=x))
    for nk,nw in ((32,40),(48,64),(80,100)): print(nk,vertex(.8,3.,1.,nk=nk,nw=nw))
    print("first order vs covariant triangle: forward and backward")
    for p in (.3,.8,1.2):
        v=vertex(p,1.,1.,order=1); print(p,v[0],triangle(0,1.),gamma0(1.),'|',v[1],triangle(-4*p*p,1.))
    print("  p   lam  M  | T0^2 | dT^2/T^2 per mu^2: bare vertex, same-long-wave vertex, +self, +tad | unitarity")
    for M in (.3,1.,):
      for lam in (1.,3.,8.):
        for p in (.1,.3,.6,.7):
            T,R=tree(p,lam); vm,vp=vertex(p,lam,M); g=gamma0(M); s=selfpart(p,lam,M); t=tadpole(p,lam,M)
            ct=-lam*g*T*T
            f=-1j/(2*p); rel=lambda a:2*np.real(f*a/T)
            un=lambda a,b:2*np.real(np.conj(T)*f*a+np.conj(R)*f*b)
            print(f"{p:.1f} {lam:.0f} {M:.1f} | {abs(T)**2:.4f} | {rel(vm):+.5f} {rel(vm+ct):+.5f} {rel(s):+.5f} {rel(t[0]):+.5f} | {un(vm,vp):.1e} {un(t[0],t[1]):.1e} {un(s,s):.1e}")

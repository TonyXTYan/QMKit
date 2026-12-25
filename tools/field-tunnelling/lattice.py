"""Second route for the loops: phi's Green function by inverting a finite-difference matrix on a line, walls and all, with no closed form. Usage: lattice.py h p lam b M"""
import sys,numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import solve_banded
h,p,lam,b,M=map(float,sys.argv[1:]); pi=np.pi; m=1.
half=7.0; n=int(round(half/h)); z=np.arange(-n,n+1)*h; N=len(z)
U=np.zeros(N)
walls=[(0.,lam)] if b==0 else [(-b/2,lam/2),(b/2,lam/2)]
for a,g in walls: U[int(round(a/h))+n]+=g/h
E=np.hypot(p,m); sh=m/(m+M)
def G(beta2,U):
    ab=np.zeros((3,N),complex); ab[0,1:]=-1/h**2; ab[2,:-1]=-1/h**2; ab[1]=2/h**2+beta2+U
    # decaying ends: the outside is replaced by its own answer
    q=1+beta2*h*h/2; r=q-np.sqrt(q*q-1+0j); r=r if abs(r)<1 else 1/r
    ab[1,0]-=r/h**2; ab[1,-1]-=r/h**2
    return solve_banded((1,1),ab,np.eye(N)/h)
# waves bent by the walls, on the same lattice
k=2*np.arcsin(p*h/2)/h
def wave():
    psi=np.zeros(N+2,complex); zz=np.arange(-n-1,n+2)*h
    psi[-1]=np.exp(1j*k*zz[-1]); psi[-2]=np.exp(1j*k*zz[-2])
    for i in range(N-1,-1,-1): psi[i]=(2-p*p*h*h+h*h*U[i])*psi[i+1]-psi[i+2]
    e0,e1=np.exp(1j*k*zz[0]),np.exp(1j*k*zz[1]); A=(psi[1]*np.conj(e0)-psi[0]*np.conj(e1))/(e1*np.conj(e0)-e0*np.conj(e1))
    return psi[1:-1]/A, 1/A
psi,T=wave(); back=psi[::-1]
x,w=leggauss(20); x=(x+1)/2; w=w/2; K=1.5*x/(1-x); dK=w*1.5/(1-x)**2
xt,wt=leggauss(10); th=(xt+1)/2*pi/2; wth=wt/2*pi/2
Pi=np.zeros((N,N)); r=np.abs(z[:,None]-z[None,:])
for Ki,di in zip(K,dK):
    for t,wd in zip(th,wth):
        om=Ki*np.cos(t); b2=1+Ki**2-(sh*E+0j)**2-2j*sh*E*om; a2=M*M+Ki**2-((1-sh)*E)**2+2j*(1-sh)*E*om
        q=1+a2*h*h/2; s=np.sqrt(q*q-1+0j); rr=q-s; rr,s=(rr,s) if abs(rr)<1 else (1/rr,-s)
        D=np.exp(np.log(rr)*(r/h))*h/(2*s)                  # Phi's Green function on the same lattice
        Pi+=np.real(2*di*wd*Ki**2*np.sin(t)/(2*pi)**2*-(G(b2,U)-G(b2,0*U))*D)
v=(back@Pi@psi)*h*h
rel=lambda a:2*np.real(-1j/(2*p)*a/T)
print(f"h={h} |T|^2={abs(T)**2:.5f}  round the wall {rel(v):+.5f}",end="")
x,w=leggauss(40); x=(x+1)/2; w=w/2; K=1.5*x/(1-x); dK=w*1.5/(1-x)**2
src=np.zeros(N)
for Ki,di in zip(K,dK):
    be2=1+Ki**2; wgt=di*Ki**2/(2*pi**2)
    free=np.real(G(be2,0*U)); src+=wgt*(np.real(np.diag(G(be2,U)))-np.diag(free))
    for a,g in walls:                       # what a weak wall gives in all, on this lattice, is put back at the wall
        j=int(round(a/h))+n; src[j]+=wgt*g*np.sum(free[:,j]**2)*h/h
dU=-.5*(np.exp(-M*r)/(2*M))@src*h
print(f"  wall's cloud {rel(np.sum(back*dU*psi)*h):+.5f}")

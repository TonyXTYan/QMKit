# Put a lab in your own page or slides

Every lab on the site can also run in a page or a slide deck of yours. You need no copy of this repository, and nothing has to be built. Labs used to be called demos, and files and code still say `demo`. Links to their old addresses, `demo/…`, still work.

| To have it | You add | It suits |
|---|---|---|
| [in a frame](#in-a-frame) | one line of HTML | a course page, a blog, a notebook |
| [in a page of yours, run by your code](#in-a-page-run-by-your-code) | one script, copied beside the page | your own buttons and layout, or a page that must work offline |
| [on a TeXCast slide](#on-a-texcast-slide) | the same script, and a few lines of LaTeX | a talk whose steps move the lab |
| [as a still picture](#as-a-still-picture) | nothing | a paper, a poster, a handout |

First find the lab's name. It is the last part of its page's address: `tunnelling` in `tonyxtyan.github.io/QMKit/lab/tunnelling/`. Under every lab a link, "Put this lab in your own page or slides", leads to its place in [Every lab's settings](settings.md), where the three pieces of code below are ready to copy.

The settings have the same names in all three.

## In a frame

Paste this where the lab should be, in any page that takes HTML:

```html live
<iframe src="https://tonyxtyan.github.io/QMKit/embed/tunnelling/?height=8&caption=on" title="A wave packet meets a wall"
  style="width: 100%; height: 420px; border: 0" loading="lazy"></iframe>
```

`embed/` in the address gives the lab by itself, where `lab/` gives its whole page. What follows the `?` sets it up. The first setting comes after `?`, each further one after `&`:

| | |
|---|---|
| a [setting of the lab](settings.md) | such as `height=8`. What you leave out starts as on the lab's own page |
| `theme=light` | for a light page. Labs are dark otherwise. `dark-contrast` and `light-contrast` are the same with more contrast. `device` goes by what the reader's device asks for |
| `wheel=safe` | colours of a phase that the colour-blind can tell apart |
| `time=0.4` | stand still at this time, in the lab's own unit. Without it the lab plays |
| `play=off` | wait for the reader to press Play |
| `controls=on` | the lab's sliders and choices, under the picture. Make the frame taller for them |
| `advanced=on` | under the picture, the settings that the lab sets apart and a part that saves a picture, frames or a film. Both start out closed |
| `time=0.4&stay=on` | stay at this time while a reader changes settings. Without `stay`, Play lets it go on from there. The games have no such time |
| `units=si` | the lab's numbers in SI units, or in `atomic`, `natural` or the field's `usual` ones, in a lab with a choice of units. Add `scale=helium`, say, for what a 1 of the lab stands for. Settings in the address stay in the lab's own units |
| `conventions=width-fwhm` | widths of packets as their full width at half height, or as `sigma`, `waist` or `amplitude`, and `rabi-half` or `rabi-full` for a Rabi frequency, in a lab that has such a number. With both, put a + between them. Settings in the address stay in the lab's own |
| `caption=on` | a sentence under the picture that says what is going on |
| `buttons=off` | no buttons on the picture |
| `sound=on` | sound from the reader's first press, in a lab that has any. Without it a frame is silent until they press its loudspeaker, and `sound=off` leaves the loudspeaker out |
| `link=off` | no link to the lab's page under it, and no circle beside it |
| `switches=off` | no circle under the picture. `switches=on` keeps it where `link=off` |
| `yaw=40`, `pitch=20`, `above=1`, `closer=2` | where a 3D picture is seen from: degrees, 0 to 1 towards straight above, and how many times as large, up to 6, in the labs with a landscape or a cloud |
| `picture=chart` | the lab's chart instead of its picture, where it has one |
| `seed=1` | the same dots every time, in a lab that has chance in it. The lab is then also worked out the same way on every device |
| `backend=js` | work the lab out in JavaScript. `rust` and, for the waves on a grid, `webgpu` are the others. Without it the reader's device decides |

Under a lab on its own page, **Advanced** has a button that copies a frame as the lab stands there: its settings, its time and its seed.

A light one that waits, with its sliders:

```html
<iframe src="https://tonyxtyan.github.io/QMKit/embed/bell/?quality=80&theme=light&controls=on&play=off" title="A Bell test"
  style="width: 100%; height: 760px; border: 0" loading="lazy"></iframe>
```

**Size.** The picture fills the frame, so give the frame a height. 420 pixels suit most labs. The games, and the labs that are taller than wide, want 560 or more.

**`title`** is what a screen reader says in place of the frame. Say what the lab shows. **`loading="lazy"`** fetches the lab only when the reader gets near it. A lab that is off the screen also stops working by itself, so a page can hold several.

**In a notebook** the frame is one line of Python:

```python
from IPython.display import IFrame

IFrame("https://tonyxtyan.github.io/QMKit/embed/tunnelling/?height=8", width="100%", height=420)
```

**What the reader can switch.** The circle under the picture opens the choices that the lab's own page has too: light or dark, more contrast, animation on or off, the colours of phases, and units and conventions where the lab has them. Each starts as the address says. Animation starts off for a reader whose device asks for less motion. A choice lasts until the reader leaves the page.

**What stays the same.** A frame shows the lab as it is on the site today, so it gains whatever the lab gains, and its look can change a little. Its address, the lab's name and the names of its settings stay. A setting that the lab doesn't know is passed over, never an error, and your browser's console says which. For a lab that must never change, copy the script, as below.

**What it asks of the reader's browser.** The frame loads from `tonyxtyan.github.io` and from nowhere else. It sets no cookies and keeps nothing.

**How finely it is drawn.** A frame goes by automatic, which begins on medium and follows how fast the pictures come. The graphics level that a reader chose on the site is not used in a frame, and there is no word for it in the address. In a page of your own code `quality` sets it: [Using and writing labs](demos.md#how-finely-it-is-drawn).

## In a page run by your code

This is a whole page. Save it as `page.html`, put [`qmkit-demos.js`](../dist/qmkit-demos.js) beside it, and open it. It needs no server and no network.

```html
<!DOCTYPE html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>How much gets through?</title>
<h1>How much gets through?</h1>
<div id="wave" style="height: 360px"></div>
<label>Height of the wall <input id="height" type="range" min="0" max="16" step="0.5" value="6"></label>
<p>Past the wall by now: <output id="past"></output></p>

<script src="qmkit-demos.js"></script>
<script>
  const view = QMKitDemos.mount(document.getElementById("wave"), "tunnelling", {
    params: { height: 6 }, theme: "light", buttons: true,
  });
  const slider = document.getElementById("height");
  slider.addEventListener("input", () => view.set({ height: slider.value }));
  view.on("frame", () => {
    document.getElementById("past").textContent = `${(100 * view.readings.beyond).toFixed(1)}%`;
  });
</script>
</html>
```

To fetch the script from a terminal:

```sh
curl -O https://raw.githubusercontent.com/TonyXTYan/QMKit/main/dist/qmkit-demos.js
```

It is one file with every lab in it, 2 MB or 0.6 MB compressed, and it brings nothing else along. Your copy stays as it is until you fetch it again. The licence is MIT: keep the notice at the top of the file.

Three things to know:

- **The element needs a height.** An empty `<div>` has none, and then there is nothing to see.
- **`view` is the lab while it runs.** `view.set({ … })` changes settings, `view.play()`, `view.pause()` and `view.seek(t)` move its clock, `view.probe(t)` keeps it at a time while settings change, `view.readings` has its numbers, and `view.destroy()` takes it away. [Using and writing labs](demos.md#in-a-page) lists the rest.
- **`QMKitDemos.panel(view, element)`** adds the words, sliders and figures that the lab has on its own page, as plain elements for you to style.

## On a TeXCast slide

[TeXCast](https://github.com/TonyXTYan/TeXCast) turns LaTeX into slides, as a PDF and as a page that is alive in a browser. If you don't have it yet, its [Getting started](https://github.com/TonyXTYan/TeXCast/blob/main/docs/GETTING-STARTED.md#install) says what to install. A lab needs what is listed there for slides, for HTML and for figures drawn by a script.

Save this as `talk.tex` and put [`qmkit-demos.js`](../dist/qmkit-demos.js) beside it:

```latex
\documentclass[aspectratio=169]{beamer}
\usepackage[short]{texcast}
\begin{document}

\begin{tcslide}[steps=3]{A wall it cannot climb}
  \Component[in=figure,align=center,script=qmkit-demos.js,width=88,height=56,
    params={height=6,time=0.1},
    at={2}{time=0.5,duration=4},
    at={3}{height=9,duration=2}]{qmkit-tunnelling}
  \Column{
    \From{1}{A packet runs at a wall higher than its energy.}

    \From{2}{Some of it gets through.}

    \From{3}{Through a higher wall, less of it does.}}
\end{tcslide}

\end{document}
```

Then build it:

```sh
git clone https://github.com/TonyXTYan/TeXCast.git
TeXCast/tools/texcast -m slides -H talk.tex
```

`build/talk.html` is the live deck, with the script inside it, so it also works where there is no network. `build/talk.pdf` has a still for every step.

- **The lab** is called `qmkit-` and its name.
- **`params`** has the settings to start from. `time` makes it stand at a time. Without one it plays by itself, and the PDF shows a typical moment.
- **`at={2}{…}`** says what is different from step 2 on. It glides there in `duration` seconds.
- **A choice** such as `shape` cannot glide, so say `types={shape=switch}` if a step changes one.
- **`width` and `height`** are millimetres of the slide, 88 by 56 for a figure beside a column.

Some labs come with a whole slide, ready to copy: steps, labels set by LaTeX, and a slider. **Copy its ready TeXCast slide** is under Advanced on the lab's page, and [As part of the slide](demos.md#as-part-of-the-slide) says what is different about it.

A slide has a few settings more, such as `points` for the size of the words: [Using and writing labs](demos.md#on-a-texcast-slide) has them all.
[`examples/texcast/qmkit-slides.tex`](../examples/texcast/qmkit-slides.tex) is a longer deck, with a slider on a slide.

### A game on a slide

On a slide a press steps the deck, so a component has no buttons of its own. A lab to play with goes in as a frame, over a still that the PDF shows. The address then has `;` where a page has `&`, because LaTeX keeps `&` for itself:

```latex
\Embed[in=figure,align=center,title=Quantum bowling,
  url={https://tonyxtyan.github.io/QMKit/embed/bowling/?theme=light;aim=2},
  link=https://tonyxtyan.github.io/QMKit/lab/bowling/]{%
  \includegraphics[width=88mm]{bowling}}
```

This one needs the network during the talk. For the still, `bowling.pdf` or `bowling.png`, see below.

## As a still picture

With Node 20.19 or later, one command writes any lab as an SVG file, on a light page unless you say `theme: "dark"`:

```sh
node -e 'require("./qmkit-demos.js"); console.log(QMKitDemos.still("bowling", { width: 880, height: 550 }))' > bowling.svg
```

`params`, `time`, `theme`, `picture` and the rest go beside `width` and `height`, as in `{ params: { aim: 2 }, time: 1.5 }`. A lab in 3D is a picture made of pixels, of several megabytes, so ask for the size you need. The others are lines and words, which stay sharp at any size.

For LaTeX, turn the file into a PDF with `rsvg-convert -f pdf -o bowling.pdf bowling.svg`.

In a page, `view.still({ width: 880, height: 550 })` gives the same for what shows at that moment.

**As a PNG or a film.** Every lab's own page has a part called **Share and save**: a button for the picture as it is, and under **Films, sizes and numbers** other sizes, an MP4 film, its frames or a table of its numbers. All of it is made in the browser, and nothing is sent anywhere. In a page of yours, `view.picture()` and `view.film()` give the same as files: see [Pictures and films](demos.md#pictures-and-films).

## If nothing shows

- **An empty space in a page:** the element has no height, or the script's address is wrong. The browser's console names a file it could not find.
- **An empty frame:** the site that you paste into may remove frames, or allow only some addresses. Its help says which.
- **A setting that does nothing:** its name or value is not one the lab has. The console says so, with a list of what there is.
- **A flat picture where you expect one with depth:** that browser has no WebGL 2, and the lab says so on the picture.
- **It stands still:** the reader's system asks for less motion. Press Play.
- **`\Component` stops the build:** Node is missing, or a setting is misspelt. The message names it. `unit=\%` in a `\Control` stops it too, for now. Write `unit=percent`.

## Something of your own

To change a lab or write a new one, read [Using and writing labs](demos.md). If you put one in a page of yours, [tell us](https://github.com/TonyXTYan/QMKit/issues), and say what was missing.

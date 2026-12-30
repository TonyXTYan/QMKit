// Where the cat of hydrogen stands in the film's world.

/** The world to a length of 1 of the cat. */
export const CAT = 5.9;
const SEAT = 6.3; // how high its middle is
/** The cat looks at us: its x is to the right, its y up and its z towards the eye, which is −y in the world. */
export const inWorld = ([x, y, z]) => [CAT * (x - 0.12), -CAT * z, SEAT + CAT * y];

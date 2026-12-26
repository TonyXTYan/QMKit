// Both labs give the same meaning to the recorded crystal model domain. Nominal wavelengths are not a whole spectrum.
import { modelDomain } from "../../js/crystals.js";

export function crystalStatus(crystal, wavelengths, temperature) {
  const it = modelDomain(crystal, { wavelengths, temperature });
  const [from, to] = it.wavelengthRange;
  const word = {
    within: "Nominal wavelengths within the recorded index-fit range; not a validated spectrum",
    outside: "Outside the recorded index-fit range; not a validated prediction",
    unknown: "Nominal wavelengths not checked",
    unavailable: "Nominal wavelengths not available",
  }[it.wavelength];
  const limit = it.temperatureRange ? ` (${it.temperatureRange.join("–")} °C)` : "";
  const warmth = it.temperature === "outside-lab" ? "outside the lab's limits" : it.temperature === "within-lab" ? "within the lab's limits" : "not established";
  return [
    ["Crystal model", `${word} (${from}–${to} µm)`],
    ["Index model source", it.source],
    ["Temperature model", `${warmth}${limit}; absolute matching temperature is not calibrated to a specimen`],
    ["Model uncertainty", "No quantified uncertainty bound; lossless idealisation, not real-equipment predictions"],
  ];
}

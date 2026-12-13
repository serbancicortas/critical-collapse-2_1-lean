module

public import CriticalCollapse.Proofs.RiEps.AnomalyBounds
public import CriticalCollapse.Proofs.Ri4293.Main

/- Proof adapted from the office Eps290 development, read-only. -/
@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/--: the source scale A=|u|²|u/v|^(c²)
and the shifted sharp radius-jet weights agree exactly. -/
theorem anomalyWeight_identities {U V s : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^(s+2)*V^(-s) = U^2*(U/V)^s ∧
    U*(U/V)^(s+1) = (U^(s+2)*V^(-s))/V ∧
    (∀ k : ℕ, U^(s+2)*V^(-s-(k:ℝ)) = (U^(s+2)*V^(-s))/V^k) := by
  have heA : U^(s+2)*V^(-s) = U^2*(U/V)^s := by
    rw [Real.rpow_add hU, Real.rpow_two, Real.div_rpow hU.le hV.le, Real.rpow_neg hV.le s]
    ring
  refine ⟨heA, ?_, ?_⟩
  · rw [Real.rpow_add (div_pos hU hV), Real.rpow_one, heA]
    ring
  · intro k
    rw [show -s-(k:ℝ) = -s + (-(k:ℝ)) by ring, Real.rpow_add hV,
      Real.rpow_neg hV.le (k:ℝ), Real.rpow_natCast]
    ring

/-- Graph node RIE-A3: the sharp and crude
third-anomaly estimates for actual frozen Region I radius derivatives.
All jet bounds are supplied by landed Region I and fourth-radius results.
The constants and common source threshold precede epsilon and the solution. -/
theorem rieA3 (Lambda : ℝ) (hLambda : Lambda < 0) (c : ℝ)
    (hc0 : 3 / 4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) O r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ p ∈ regionI c Lambda uIn,
      let D := regionI c Lambda uIn
      eps * (2 - eps) * |partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) p| ≤
        C * eps * |p.1|^(c^2+2) * |p.2|^(-c^2-3) ∧
      eps * (2 - eps) * |partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) p| ≤
        C * eps * |p.2|^(-3 : ℝ) := by
  obtain ⟨C2, hC2, U2, hU2, H2⟩ := Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Lambda hLambda hc0 hc1
  obtain ⟨C3, hC3, U3, hU3, H3⟩ := Ria279.mainPropositionRegionI_c3_rBound5 c Lambda hLambda hc0 hc1
  obtain ⟨C4, hC4, H4⟩ := Ri4293.r1fRi4 Lambda hLambda c hc0 hc1
  let UF := R1fu287.r1fU_UF Lambda hLambda c hc0 hc1
  have hUF : 0 < UF := (R1fu287.r1fU Lambda hLambda c hc0 hc1).2.2.2.2.1
  let K := (4:ℝ)^zC c * |Lambda|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  let UB := bootstrapThreshold Lambda (c^2) K
  have hUB : 0 < UB := riaBc_threshold_positive hLambda hc0 hc1 hK
  let U := min UF (min U2 (min U3 UB))
  let B := 1 + C2 + C3 + C4
  have hB : 0 < B := by dsimp [B]; positivity
  have hC2B : C2 ≤ B := by dsimp [B]; linarith
  have hC3B : C3 ≤ B := by dsimp [B]; linarith
  have hC4B : C4 ≤ B := by dsimp [B]; linarith
  let M := K^(-c^2)
  have hM : 0 < M := Real.rpow_pos_of_pos hK _
  let L := 4 * B + 48 * B^2 * M + 128 * B^3 * M^2
  have hL : 0 < L := by dsimp [L]; positivity
  let C := 2 * L * (1 + M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hLC : 2 * L ≤ C := by dsimp [C]; nlinarith
  have hLMC : 2 * L * M ≤ C := by dsimp [C]; nlinarith
  refine ⟨U, lt_min hUF (lt_min hU2 (lt_min hU3 hUB)), C, hC, ?_⟩
  intro uIn huIn O r phi hs hdata eps heps p hp
  have hsmall : uIn ∈ Ico (-UF) 0 ∧ uIn ∈ Ico (-U2) 0 ∧ uIn ∈ Ico (-U3) 0 ∧ |uIn| ≤ UB := by
    have h1 := min_le_left UF (min U2 (min U3 UB))
    have h2 := (min_le_right UF (min U2 (min U3 UB))).trans (min_le_left U2 (min U3 UB))
    have h3 := (min_le_right UF (min U2 (min U3 UB))).trans
      ((min_le_right U2 (min U3 UB)).trans (min_le_left U3 UB))
    have h4 := (min_le_right UF (min U2 (min U3 UB))).trans
      ((min_le_right U2 (min U3 UB)).trans (min_le_right U3 UB))
    rw [abs_of_neg huIn.2]
    exact ⟨⟨by linarith [huIn.1], huIn.2⟩, ⟨by linarith [huIn.1], huIn.2⟩,
      ⟨by linarith [huIn.1], huIn.2⟩, by linarith [huIn.1]⟩
  let D := regionI c Lambda uIn
  have heD : D = regionK (c^2) K uIn := Ria279.regionI_eq_regionK (by linarith)
  have hsK : IsDoubleNullSolution 2 Lambda (regionK (c^2) K uIn) O r phi := by
    rw [← heD]
    exact hs
  have hpos : ∀ q ∈ regionK (c^2) K uIn, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    have hqD : q ∈ D := by rwa [heD]
    have hd := hdata.1 q hqD
    exact lt_of_le_of_ne hd.1 (fun he => hlt.ne (hd.2.mp he.symm))
  have hcenter : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ O (t,t) = 1 ∧ phi (t,t) = phiCenterLog c t := by
    intro t ht
    have htD : (t,t) ∈ D := by rwa [heD]
    have hh := hdata.2 (t,t) htD rfl
    refine ⟨(hdata.1 (t,t) htD).2.mpr rfl, ?_, hh.2.2.2.2.1, hh.2.1⟩
    rw [← heD]
    exact hh.1
  have hRad := riaBc_global_radius_errors hLambda hc0 hc1 hK huIn.2 hsmall.2.2.2 hsK hpos hcenter
  rw [← heD] at hRad
  obtain ⟨hAll, _hGeo⟩ := Ria279.mainPropositionRegionI_geometry7 hLambda hc0 hc1 huIn.2 hsmall.2.2.2 hs hdata
  have hr4 : ContDiffOn ℝ 4 r D := (hAll 3 (by norm_num)).2.2.2.1
  obtain ⟨hu, hv, _hvu, _hu1, _hu3, _hcurve, hweight⟩ :=
    Ri4293.regionI_fourth_coords hLambda hc0 hc1 hsmall.1 hp
  have hUabs : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVabs : 0 < |p.2| := abs_pos.mpr hv.ne
  let A := |p.1|^(c^2+2) * |p.2|^(-c^2)
  obtain ⟨heA, heX, heJet⟩ := anomalyWeight_identities (s := c^2) hUabs hVabs
  have heJ2 := heJet 2
  have heJ3 := heJet 3
  norm_num only [Nat.cast_ofNat] at heJ2 heJ3
  have he0 : 0 ≤ eps := heps.1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAM : A ≤ M := by
    change |p.1|^(c^2+2) * |p.2|^(-c^2) ≤ M
    rw [heA]
    exact hweight
  have hradp := hRad p hp
  have hr0 : 0 ≤ r p := (hdata.1 p hp).1
  have hru : r p ≤ |p.1| := by
    rw [abs_of_neg hu]
    linarith [hradp.2.2.2.2.2.1]
  have h2raw := (H2 uIn hsmall.2.1 O r phi hs hdata p hp).2.2.2.2.2.1
  have h3raw := H3 uIn hsmall.2.2.1 O r phi hs hdata p hp
  have h4raw := H4 uIn hsmall.1 O r phi hs hdata p hp
  have h2 : |partialV D (partialV D r) p| ≤ B * A / |p.2| := by
    calc
      _ ≤ C2 * r p * (|p.1|/|p.2|)^(c^2+1) := h2raw
      _ ≤ B * |p.1| * (|p.1|/|p.2|)^(c^2+1) := by gcongr
      _ = B * A / |p.2| := by dsimp [A]; rw [mul_assoc, heX]; ring
  have h3 : |partialV D (partialV D (partialV D r)) p| ≤ B * A / |p.2|^2 := by
    calc
      _ ≤ C3 * |p.1|^(c^2+2) * |p.2|^(-c^2-2) := h3raw
      _ ≤ B * |p.1|^(c^2+2) * |p.2|^(-c^2-2) := by gcongr
      _ = B * A / |p.2|^2 := by dsimp [A]; rw [mul_assoc, heJ2]; ring
  have h4 : |partialV D (partialV D (partialV D (partialV D r))) p| ≤ B * A / |p.2|^3 := by
    calc
      _ ≤ C4 * |p.1|^(c^2+2) * |p.2|^(-c^2-3) := h4raw
      _ ≤ B * |p.1|^(c^2+2) * |p.2|^(-c^2-3) := by gcongr
      _ = B * A / |p.2|^3 := by dsimp [A]; rw [mul_assoc, heJ3]; ring
  have hb := rieA3_of_radiusJetBounds hs.2.1 hr4
    (fun q hq => by linarith [(hRad q hq).1]) hp hA hAM hVabs hB.le heps.1 heps.2 hradp.1 h2 h3 h4
  constructor
  · calc
      _ ≤ 2 * L * eps * A / |p.2|^3 := hb.1
      _ ≤ C * eps * A / |p.2|^3 := by gcongr
      _ = (C * eps) * (A / |p.2|^3) := by ring
      _ = C * eps * |p.1|^(c^2+2) * |p.2|^(-c^2-3) := by
        dsimp [A]
        rw [← heJ3]
        ring
  · calc
      _ ≤ 2 * L * M * eps / |p.2|^3 := hb.2
      _ ≤ C * eps / |p.2|^3 := by gcongr
      _ = C * eps * |p.2|^(-3 : ℝ) := by
        rw [Real.rpow_neg (abs_nonneg _) (3 : ℝ), Real.rpow_ofNat]
        ring

end CriticalCollapse.RiEps

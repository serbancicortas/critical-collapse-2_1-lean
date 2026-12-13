module

public import CriticalCollapse.Proofs.RrChainB.RegionCentre
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull J0c RrChainB
open scoped Function

private theorem logGammaCentre
    {D : Set (ℝ × ℝ)} {Λ a b h : ℝ} {O r f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r f) (hd : HasCenterData D g O r f)
    (hab : a < b) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) :
    let L := fun q => Real.log (Model2.renormLapse D O r q)
    ContDiffOn ℝ 2 L D ∧
    ∀ s ∈ Icc a b,
      L (s,s) = Real.log 2 ∧
      partialU D L (s,s) = 0 ∧ partialV D L (s,s) = 0 ∧
      partialU D (partialU D L) (s,s) = (partialV D f (s,s))^2 ∧
      partialU D (partialV D L) (s,s) = -(partialV D f (s,s))^2 ∧
      partialV D (partialV D L) (s,s) = (partialV D f (s,s))^2 := by
  intro L
  have hD := hs.2.1
  have hRv : ContDiffOn ℝ 2 (partialV D r) D :=
    contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) hD
  have hL : ContDiffOn ℝ 2 L D :=
    ((hs.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).div hRv
      (fun p hp => (hP p hp).ne')).log
        (fun p hp => div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' (hP p hp).ne')
  refine ⟨hL, ?_⟩
  have hDiag (s : ℝ) (ht : s ∈ Icc a b) : (s,s) ∈ D := by
    simpa using htube s ht 0 ⟨le_rfl, hh.le⟩
  have hR (s : ℝ) (ht : s ∈ Icc a b) : r (s,s) = 0 :=
    (hd.1 _ (hDiag s ht)).2.mpr rfl
  have hV (s : ℝ) (ht : s ∈ Icc a b) : partialV D r (s,s) = 1/2 :=
    (hd.2 _ (hDiag s ht) rfl).1
  have h0 (s : ℝ) (ht : s ∈ Icc a b) : L (s,s) = Real.log 2 := by
    dsimp only [L, Model2.renormLapse]
    rw [(hd.2 _ (hDiag s ht) rfl).2.2.2.2.1, hV s ht]
    norm_num
  have traceZero {F : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F D) {k : ℝ}
      (hF0 : ∀ s ∈ Icc a b, F (s,s) = k) (s : ℝ) (ht : s ∈ Icc a b) :
      partialU D F (s,s) + partialV D F (s,s) = 0 := by
    have htrace := hasDerivWithinAt_diagonal (hF _ (hDiag s ht)) hDiag
    have hconst := (hasDerivWithinAt_const s (Icc a b) k).congr hF0 (hF0 s ht)
    exact (uniqueDiffOn_Icc hab s ht).eq_deriv _ htrace hconst
  let k := fun p => (partialV D f p)^2 / partialV D r p
  have hRay : EqOn (partialV D L) (fun p => r p * k p) D := by
    intro p hp
    simpa only [L, k, mul_div_assoc] using Ident.pDvLogGamma_fst hs hp (hP _ hp).ne'
  have hLV (s : ℝ) (ht : s ∈ Icc a b) : partialV D L (s,s) = 0 := by
    exact (hRay (hDiag s ht)).trans (by dsimp only; rw [hR s ht, zero_mul])
  have hLU (s : ℝ) (ht : s ∈ Icc a b) : partialU D L (s,s) = 0 := by
    simpa only [hLV s ht, add_zero] using traceZero (hL.differentiableOn (by norm_num)) h0 s ht
  intro s ht
  have hp := hDiag s ht
  have dr := hs.2.2.2.1.differentiableOn (by norm_num)
  have hRU : partialU D r (s,s) = -(1/2 : ℝ) := by linarith [traceZero dr hR s ht, hV s ht]
  have hfV : ContDiffOn ℝ 1 (partialV D f) D :=
    contDiffOn_partialV (hs.2.2.2.2.1.of_le (by norm_num)) hD
  have dk : DifferentiableWithinAt ℝ k D (s,s) :=
    ((hfV.pow 2).div (hRv.of_le (by norm_num)) (fun p hp => (hP p hp).ne')).differentiableOn
      (by norm_num) _ hp
  have hUV : partialU D (partialV D L) (s,s) = -(partialV D f (s,s))^2 := by
    rw [partialU_congr hRay hp, partialU_mul (hD _ hp) (dr _ hp) dk,
      hRU, hR s ht, zero_mul, add_zero]
    dsimp only [k]
    rw [hV s ht]
    ring
  have hVV : partialV D (partialV D L) (s,s) = (partialV D f (s,s))^2 := by
    rw [partialV_congr hRay hp, partialV_mul (hD _ hp) (dr _ hp) dk,
      hR s ht, zero_mul, add_zero]
    dsimp only [k]
    rw [hV s ht]
    ring
  have hLUp : ContDiffOn ℝ 1 (partialU D L) D := contDiffOn_partialU hL hD
  have hUU := traceZero (hLUp.differentiableOn (by norm_num)) hLU s ht
  rw [← partialU_partialV_comm hL hD hp (rr63Dc2J_centreAccumulation hab hh htube ht),
    hUV] at hUU
  exact ⟨h0 s ht, hLU s ht, hLV s ht, by linarith, hUV, hVV⟩

/-- The bootstrap's three fields have vanishing centre jets on a common
outward tube. Both backgrounds and differences use the domain of the tube. -/
theorem frozenBootstrap_centreJets
    {D : Set (ℝ × ℝ)} {Λ c ε a b h : ℝ} {O r f OE rE fE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r f) (he : IsDoubleNullSolution 3 Λ D OE rE fE)
    (hd : HasCenterData D (phiCenterLog c) O r f)
    (hdE : HasCenterData D (phiCenterLog ((1-ε)*c)) OE rE fE)
    (hab : a < b) (hb : b < 0) (hh : 0 < h)
    (htube : ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 h, (s,s+t) ∈ D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) (hPE : ∀ p ∈ D, 0 < partialV D rE p) :
    let γ := Model2.renormLapse D O r
    let γE := Model2.renormLapse D OE rE
    ∀ s ∈ Icc a b, ∀ i j : ℕ, i+j ≤ 2 →
      ((partialU D)^[i] ((partialV D)^[j] (RiEps.scalarDifference f fE ε))) (s,s) = 0 ∧
      ((partialU D)^[i] ((partialV D)^[j] (RiEps.radiusDifference r rE))) (s,s) = 0 ∧
      ((partialU D)^[i] ((partialV D)^[j] (RiEps.logarithmicGammaDifference γ γE ε))) (s,s) = 0 := by
  intro γ γE s ht i j hij
  have hp : (s,s) ∈ D := by simpa using htube s ht 0 ⟨le_rfl, hh.le⟩
  have hD := hs.2.1
  have hB := rr63Dc2J_onSourceTube (c := c) (eps := 0) hs hs hd
    (by simpa only [sub_zero, one_mul] using (show
      HasCenterData D (fun s => -c*Real.log (-s)) O r f from hd)) hab hb hh htube
  have hE := rr63Dc2J_onSourceTube (c := c) (eps := ε) hs he hd hdE hab hb hh htube
  obtain ⟨rU, rUV, rVV, rUU, _⟩ := hB.2 s ht
  obtain ⟨rEU, rEUV, rEVV, rEUU, _, _, _, _, hf⟩ := hE.2 s ht
  refine ⟨hf i j (by omega), ?_, ?_⟩
  · have h0 := (hd.1 _ hp).2.mpr rfl
    have h0E := (hdE.1 _ hp).2.mpr rfl
    have hv := (hd.2 _ hp rfl).1
    have hvE := (hdE.2 _ hp rfl).1
    have hlin := mixedJet_sub_constMul hD 2
      (he.2.2.2.1.of_le (by norm_num)) (hs.2.2.2.1.of_le (by norm_num)) 1 i j hij (s,s) hp
    simp only [one_mul] at hlin
    unfold RiEps.radiusDifference
    rw [hlin]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    all_goals first | omega | simp only [h0, h0E, hv, hvE, rU, rEU, rUV, rEUV, rUU, rEUU,
      rVV, rEVV, sub_self]
  · have hScale : partialV D fE (s,s) = (1-ε)*partialV D f (s,s) := by
      have hj := hf 0 1 (by decide)
      unfold RiEps.scalarDifference at hj
      rw [mixedJet_sub_constMul hD 2
        (he.2.2.2.2.1.of_le (by norm_num)) (hs.2.2.2.2.1.of_le (by norm_num)) _ 0 1
        (by decide) _ hp] at hj
      simpa only [Function.iterate_zero_apply, Function.iterate_one, sub_eq_zero] using hj
    obtain ⟨hg, hc⟩ := logGammaCentre hs hd hab hh htube hP
    obtain ⟨hgE, hcE⟩ := logGammaCentre he hdE hab hh htube hPE
    obtain ⟨g0, gU, gV, gUU, gUV, gVV⟩ := hc s ht
    obtain ⟨gE0, gEU, gEV, gEUU, gEUV, gEVV⟩ := hcE s ht
    let A := ε*(2-ε)*Real.log 2
    let L := fun q => Real.log (γ q)
    let LE := fun q => Real.log (γE q)
    let F := fun q => LE q - A
    have hF : ContDiffOn ℝ 2 F D := hgE.sub contDiffOn_const
    have hL : ContDiffOn ℝ 2 L D := hg
    have hlin := mixedJet_sub_constMul hD 2 hF hL ((1-ε)^2) i j hij (s,s) hp
    have hconst := mixedJet_sub_constMul hD 2 (f := LE) (g := fun _ => A)
      hgE contDiffOn_const 1 i j hij (s,s) hp
    simp only [one_mul] at hconst
    have hDef : RiEps.logarithmicGammaDifference γ γE ε =
        fun q => F q - (1-ε)^2 * L q := by
      funext q
      dsimp only [RiEps.logarithmicGammaDifference, F, L, LE, A]
      ring
    rw [hDef, hlin, hconst]
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    change LE (s,s) = Real.log 2 at gE0
    change L (s,s) = Real.log 2 at g0
    change partialU D LE (s,s) = _ at gEU
    change partialU D L (s,s) = _ at gU
    change partialV D LE (s,s) = _ at gEV
    change partialV D L (s,s) = _ at gV
    change partialU D (partialU D LE) (s,s) = _ at gEUU
    change partialU D (partialU D L) (s,s) = _ at gUU
    change partialU D (partialV D LE) (s,s) = _ at gEUV
    change partialU D (partialV D L) (s,s) = _ at gUV
    change partialV D (partialV D LE) (s,s) = _ at gEVV
    change partialV D (partialV D L) (s,s) = _ at gVV
    have uConst (k : ℝ) : partialU D (fun _ => k) = fun _ => 0 := by
      funext p
      simp [partialU]
    have vConst (k : ℝ) : partialV D (fun _ => k) = fun _ => 0 := by
      funext p
      simp [partialV]
    interval_cases i <;> interval_cases j <;>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    all_goals first | omega | (simp only [uConst, vConst, g0, gE0, gU, gEU, gV, gEV, gUU,
      gEUU, gUV, gEUV, gVV, gEVV, hScale]; (try dsimp only [A]); ring)

end CriticalCollapse.Cond

module

public import CriticalCollapse.Proofs.RiiOwnerB.EnergyExtension
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarEnergy
public import CriticalCollapse.Proofs.RiiOwnerB.RegionExtension

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory DoubleNull

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(f)): the source incoming
energy oscillation gives a square-root modulus after the incoming weight
cancels the inverse-radius factor. -/
theorem incomingScalar_energy_square_oscillation {Λ u a b X E : ℝ}
    {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hab : a ≤ b) (hX : 0 < X) (hE0 : 0 ≤ E)
    (hseg : ∀ V ∈ Icc a b, (u, V) ∈ D)
    (hpi : ∀ V ∈ Icc a b, (u, V) ∈ closure (interior D))
    (hrad : ∀ V ∈ Icc a b, X / 4 ≤ R (u, V))
    (hru : ∀ V ∈ Icc a b, |partialU D R (u, V)| ≤ 1)
    (hE : (∫ V in a..b, partialV D Φ (u, V) ^ 2) ≤ E) :
    (Real.sqrt X * (Real.sqrt (R (u, b)) * partialU D Φ (u, b) -
      Real.sqrt (R (u, a)) * partialU D Φ (u, a))) ^ 2 ≤ (b - a) * E := by
  have H := incomingScalar_energy_oscillation hsol hab hX hseg hpi hrad hru hE
  have hi : Real.sqrt X * X ^ (-(1 / 2) : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
    norm_num
  have H' := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg X)
  rw [← mul_assoc (Real.sqrt X), ← mul_assoc (Real.sqrt X), hi, one_mul] at H'
  have Habs : |Real.sqrt X * (Real.sqrt (R (u, b)) * partialU D Φ (u, b) -
      Real.sqrt (R (u, a)) * partialU D Φ (u, a))| ≤ Real.sqrt (b - a) * Real.sqrt E := by
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg X)] using H'
  have Hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 Habs
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hX.le,
    Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hE0] using Hsq

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(f)): actual finite slice
energy bounds construct the joint incoming scalar extension. This proves
the missing uniform-Cauchy/gluing step without an outgoing pointwise scalar
bound, and without assuming derivatives of an extended solution. -/
theorem incomingScalar_energy_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn E : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hE0 : 0 ≤ E)
    {O R Φ R₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hR : ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eR : EqOn R₀ R (regionIIV n c Λ uIn))
    (hRpos : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < R₀ p)
    (hrad : ∀ p ∈ regionIIV n c Λ uIn, |p.1| / 4 ≤ R p)
    (hru : ∀ p ∈ regionIIV n c Λ uIn, |partialU (regionIIV n c Λ uIn) R p| ≤ 1)
    (hE : ∀ p ∈ regionIIV n c Λ uIn,
      (∫ V in coordV n (vCurve c Λ p.1)..p.2,
        partialV (regionIIV n c Λ uIn) Φ (p.1, V) ^ 2) ≤ E) :
    ∃ A₀ : ℝ × ℝ → ℝ,
      ContinuousOn A₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn A₀ (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let S := Ico uIn (0 : ℝ)
  let b : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
  let F : ℝ × ℝ → ℝ := fun p => Real.sqrt |p.1| * (Real.sqrt (R p) * partialU P Φ p)
  obtain ⟨hb, hbneg, ⟨M, hbM⟩, hP, hQ⟩ := regionIIV_strip_geometry hn hc hΛ (uIn := uIn)
  change P = {p | p.1 ∈ S ∧ p.2 ∈ Ico (b p.1) 0} at hP
  change Q = {p | p.1 ∈ S ∧ p.2 ∈ Icc (b p.1) 0} at hQ
  have hFc : ContinuousOn F P :=
    continuous_fst.abs.sqrt.continuousOn.mul (hsol.2.2.2.1.continuousOn.sqrt.mul
      (contDiffOn_partialU (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn)
  have hos (u : ℝ) (hu : u ∈ S) (v w : ℝ) (hv : v ∈ Ico (b u) 0)
      (hw : w ∈ Ico (b u) 0) (hvw : v ≤ w) :
      (F (u, w) - F (u, v)) ^ 2 ≤ E * |w - v| := by
    have hm (t : ℝ) (ht : t ∈ Icc (b u) w) : (u, t) ∈ P := by
      rw [hP]
      exact ⟨hu, ht.1, ht.2.trans_lt hw.2⟩
    have hline : ContinuousOn (fun V => (u, V)) (Icc (b u) w) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hf : ContinuousOn (fun V => partialV P Φ (u, V) ^ 2) (Icc (b u) w) :=
      (((contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn).comp hline hm).pow 2
    have hi₁ := (hf.mono (Icc_subset_Icc_right hvw)).intervalIntegrable_of_Icc (μ := volume) hv.1
    have hi₂ := (hf.mono (Icc_subset_Icc_left hv.1)).intervalIntegrable_of_Icc (μ := volume) hvw
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    have hflux := hE (u, w) (hm w ⟨hw.1, le_rfl⟩)
    have hnonneg : 0 ≤ ∫ V in b u..v, partialV P Φ (u, V) ^ 2 :=
      intervalIntegral.integral_nonneg hv.1 (fun _ _ => sq_nonneg _)
    have hslice : (∫ V in v..w, partialV P Φ (u, V) ^ 2) ≤ E := by
      change (∫ V in b u..w, partialV P Φ (u, V) ^ 2) ≤ E at hflux
      linarith only [hadd, hflux, hnonneg]
    have hseg (V : ℝ) (hV : V ∈ Icc v w) : (u, V) ∈ P := hm V ⟨hv.1.trans hV.1, hV.2⟩
    have H := incomingScalar_energy_square_oscillation hsol hvw (abs_pos.mpr hu.2.ne) hE0
      hseg (fun V hV => (regionIIV_calculus hn hc hΛ).2 (hseg V hV))
      (fun V hV => hrad _ (hseg V hV)) (fun V hV => hru _ (hseg V hV)) hslice
    dsimp only [F]
    rw [abs_of_nonneg (sub_nonneg.mpr hvw)]
    convert H using 1 <;> ring
  obtain ⟨G, hG, eG⟩ := graphExtension_of_vertical_square_bound hb hbneg hbM hE0
    (by rwa [← hP]) (by
      intro u hu v hv w hw
      rcases le_total v w with hvw | hwv
      · have H := hos u hu v w hv hw hvw
        simpa only [sub_sq_comm (F (u, v)), abs_sub_comm v] using H
      · exact hos u hu w v hw hv hwv)
  have hGQ : ContinuousOn G Q := by rwa [← hQ] at hG
  have eGP : EqOn G F P := by rwa [← hP] at eG
  have hX (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < |p.1| := by
    rw [hQ] at hp
    exact abs_pos.mpr hp.1.2.ne
  let A₀ : ℝ × ℝ → ℝ := fun p => G p / (Real.sqrt |p.1| * Real.sqrt (R₀ p))
  refine ⟨A₀, hGQ.div (continuous_fst.abs.sqrt.continuousOn.mul hR.sqrt)
    (fun p hp => mul_ne_zero (Real.sqrt_pos.mpr (hX p hp)).ne'
      (Real.sqrt_pos.mpr (hRpos p hp)).ne'), ?_⟩
  intro p hp
  dsimp only [A₀]
  rw [eGP hp, eR hp]
  dsimp only [F]
  have hden : Real.sqrt |p.1| * Real.sqrt (R p) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (hX p (Or.inl hp))).ne'
      (Real.sqrt_pos.mpr (eR hp ▸ hRpos p (Or.inl hp))).ne'
  rw [← mul_assoc, mul_div_cancel_left₀ _ hden]

end CriticalCollapse.RiiOwnerB

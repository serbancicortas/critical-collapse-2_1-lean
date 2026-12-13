module

public import CriticalCollapse.Proofs.LocexLean.EnergyEstimate
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set MeasureTheory CentreExt LocexLean Loc4
open scoped ENNReal

/-- Locality of within-domain partials: if `K ⊆ E`, `K` has unique derivatives at `q ∈ K`
and `f` is differentiable within `E` at `q`, the `K`-partials equal the `E`-partials. -/
theorem partial_mono {K E : Set (ℝ × ℝ)} (hKE : K ⊆ E) {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f E q) (hK : UniqueDiffWithinAt ℝ K q) :
    partialU K f q = partialU E f q ∧ partialV K f q = partialV E f q := by
  have h := (hf.hasFDerivWithinAt).mono hKE
  exact ⟨DoubleNull.partialU_eq_of_hasFDerivWithinAt h hK,
    DoubleNull.partialV_eq_of_hasFDerivWithinAt h hK⟩

/-- Second `∂_ρ` partial: locality for a `C²` function. -/
theorem partialUU_mono {K E : Set (ℝ × ℝ)} (hKE : K ⊆ E) (hE : UniqueDiffOn ℝ E)
    (hK : UniqueDiffOn ℝ K) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f E) {q : ℝ × ℝ}
    (hq : q ∈ K) :
    partialU K (partialU K f) q = partialU E (partialU E f) q ∧
    partialV K (partialV K f) q = partialV E (partialV E f) q := by
  have h1 : EqOn (partialU K f) (partialU E f) K := fun p hp =>
    (partial_mono hKE (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) (hKE hp))
      (hK p hp)).1
  have h2 : EqOn (partialV K f) (partialV E f) K := fun p hp =>
    (partial_mono hKE (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) (hKE hp))
      (hK p hp)).2
  constructor
  · rw [DoubleNull.partialU_congr h1 hq]
    exact (partial_mono hKE (DoubleNull.differentiableWithinAt_partialU hf hE (hKE hq)) (hK q hq)).1
  · rw [DoubleNull.partialV_congr h2 hq]
    exact (partial_mono hKE (DoubleNull.differentiableWithinAt_partialV hf hE (hKE hq)) (hK q hq)).2

/-- Graph node P:local-existence-at-center-proposition#energy-estimate-rho-t
(`main-2026-12-04.tex C^k` (`k ≥ 2`)
solution of the double-null system on `D_{u_in,v_0}` in a centre-normalized gauge with centre
data `φ_Γ`, written in `(ρ,t)` coordinates (`∂_ρ = partialU E`, `∂_t = partialV E`,
`E = rhoTDomain D`), for every `(u,v) ∈ D` and `0 ≤ ρ' ≤ (v-u)/2` the displayed a-priori
energy estimate holds; all integrals are extended nonnegative integrals (integrands are
nonnegative off `Γ` and `r, ∂_ρ r > 0` off `Γ` by LOCEX-POS). `Λ ≤ 0` is the standing sign
convention of the paper (needed for LOCEX-POS). -/
theorem localExistenceAtCenter_energyEstimateRhoT {k : ℕ} {Λ uIn v0 : ℝ} (hΛ : Λ ≤ 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} {φΓ : ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (centreTriangle uIn v0) Ω2 r φ)
    (hnorm : Model2.IsCenterNormalized (centreTriangle uIn v0) r)
    (hdata : Model2.HasCenterData (centreTriangle uIn v0) Ω2 φ φΓ)
    {u v ρ' : ℝ} (huIn : uIn ≤ u) (huv : u ≤ v) (hv : v ≤ v0)
    (hρ0 : 0 ≤ ρ') (hρ : ρ' ≤ (v - u) / 2) :
    (∫⁻ t in Icc (u + ρ') (v - ρ'), ENNReal.ofReal
        (partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ', t) ^ 2 +
         partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ', t) ^ 2)) +
    (∫⁻ ρ in Icc 0 ρ', ∫⁻ t in Icc (u + ρ) (v - ρ), ENNReal.ofReal
        (partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) (ρ, t) /
            pullbackRhoT r (ρ, t) *
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, t) ^ 2)) +
    (∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal
        ((partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, u + ρ) +
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, u + ρ)) ^ 2)) +
    (∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal
        ((partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, v - ρ) -
          partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, v - ρ)) ^ 2)) ≤
    (∫⁻ t in Icc u v, ENNReal.ofReal (deriv φΓ t ^ 2)) +
    (∫⁻ ρ in Icc 0 ρ', ∫⁻ t in Icc (u + ρ) (v - ρ), ENNReal.ofReal
        (partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) (ρ, t) ^ 2 /
            (pullbackRhoT r (ρ, t) *
              partialU (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT r) (ρ, t)) *
          partialV (rhoTDomain (centreTriangle uIn v0)) (pullbackRhoT φ) (ρ, t) ^ 2)) := by
  rcases huv.eq_or_lt with hEq | huv'
  · subst hEq
    have h0 : ρ' = 0 := by linarith
    subst h0
    simp
  have hk2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    obtain ⟨hk, -⟩ := hsol
    exact_mod_cast hk
  obtain ⟨hk, hD, hΩc, hrc, hφc, hΩpos, heq⟩ := hsol
  have huIn0 : uIn < v0 := by linarith
  have hΩ2 : ContDiffOn ℝ 2 Ω2 (centreTriangle uIn v0) := hΩc.of_le hk2
  have hr2 : ContDiffOn ℝ 2 r (centreTriangle uIn v0) :=
    hrc.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1))
  have hφ2 : ContDiffOn ℝ 2 φ (centreTriangle uIn v0) := hφc.of_le hk2
  set D := centreTriangle uIn v0 with hDdef
  set E := rhoTDomain D with hEdef
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_rhoTDomain hD
  have hint : ∀ p ∈ D, p ∈ closure (interior D) := fun p hp =>
    mem_closure_interior_centreTriangle huIn0 hp
  have hrt2 : ContDiffOn ℝ 2 (pullbackRhoT r) E := contDiffOn_pullbackRhoT hr2
  have hφt2 : ContDiffOn ℝ 2 (pullbackRhoT φ) E := contDiffOn_pullbackRhoT hφ2
  -- the sub-trapezoid
  have hKE : energyTrapezoid u v ⊆ E := by
    intro q hq
    have h : rhoTInv q ∈ D := by
      obtain ⟨h0, h1, h2⟩ := hq
      refine ⟨?_, ?_, ?_⟩ <;> simp only [rhoTInv] <;> linarith
    exact h
  have hKOE : energyOffCentre u v ⊆ E := fun q hq => hKE hq.1
  obtain ⟨hKO, -⟩ := locexE_offCentre_geometry huv'
  have hK : UniqueDiffOn ℝ (energyTrapezoid u v) := by
    rw [locexE_trapezoid_eq_deltaJ]
    exact uniqueDiffOn_deltaJ u (sub_pos.mpr huv')
  -- positivity from LOCEX-POS
  have hrz : ∀ s : ℝ, ((s, s) : ℝ × ℝ) ∈ D → r (s, s) = 0 := by
    intro s hs
    have hmem : ((s, s) : ℝ × ℝ) ∈ D ∩ centerLine := ⟨hs, rfl⟩
    rw [← hnorm.1] at hmem
    exact hmem.2
  have hpos := LocPos.locexPos hr2 hΛ hΩ2.continuousOn (fun p hp => (hΩpos p hp).le)
    (fun p hp => (heq p hp).2.1)
    (fun s hs => hrz s ⟨hs.1, le_rfl, hs.2⟩)
    (fun s hs => hnorm.2 s ⟨hs.1, le_rfl, hs.2⟩)
  -- first partials at a point, second order wave operator
  have hρ1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (pullbackRhoT f) q = partialV D f (rhoTInv q) - partialU D f (rhoTInv q) :=
    fun hf q hq => partialU_pullbackRhoT (hE q hq)
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hq)
  have ht1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialV E (pullbackRhoT f) q = partialU D f (rhoTInv q) + partialV D f (rhoTInv q) :=
    fun hf q hq => partialV_pullbackRhoT (hE q hq)
      (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) hq)
  have hw : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ q ∈ E,
      partialU E (partialU E (pullbackRhoT f)) q - partialV E (partialV E (pullbackRhoT f)) q =
        -4 * partialU D (partialV D f) (rhoTInv q) :=
    fun hf q hq => waveOp_pullbackRhoT hD hf hq (hint _ hq)
  have h1 : ∀ q ∈ E,
      pullbackRhoT r q * (partialU E (partialU E (pullbackRhoT φ)) q -
          partialV E (partialV E (pullbackRhoT φ)) q) +
        partialU E (pullbackRhoT r) q * partialU E (pullbackRhoT φ) q =
      partialV E (pullbackRhoT r) q * partialV E (pullbackRhoT φ) q := by
    intro q hq
    have e1 := (heq _ hq).1
    rw [hw hφ2 q hq, hρ1 hr2 q hq, hρ1 hφ2 q hq, ht1 hr2 q hq, ht1 hφ2 q hq,
      pullbackRhoT_apply]
    linear_combination (-2 : ℝ) * e1
  -- locality of partials on the sub-trapezoid
  have hpart : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f E → ∀ q ∈ energyTrapezoid u v,
      partialU (energyTrapezoid u v) f q = partialU E f q ∧
      partialV (energyTrapezoid u v) f q = partialV E f q := fun hf q hq =>
    partial_mono hKE (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) (hKE hq))
      (hK q hq)
  have hpartO : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f E → ∀ q ∈ energyOffCentre u v,
      partialU (energyOffCentre u v) f q = partialU E f q ∧
      partialV (energyOffCentre u v) f q = partialV E f q := fun hf q hq =>
    partial_mono hKOE (DoubleNull.differentiableWithinAt_of_contDiffOn hf (by norm_num) (hKOE hq))
      (hKO q hq)
  -- radius positivity off the centre
  have hrpos : ∀ q ∈ energyOffCentre u v, 0 < pullbackRhoT r q ∧
      0 < partialU E (pullbackRhoT r) q := by
    intro q hq
    have hqE : q ∈ E := hKOE hq
    have hqD : rhoTInv q ∈ D := hqE
    obtain ⟨-, -, -, hρ, hp⟩ := hpos _ hqD
    have hlt : (rhoTInv q).1 < (rhoTInv q).2 := by
      have h0 : 0 < q.1 := hq.2
      simp only [rhoTInv]; linarith
    refine ⟨by rw [pullbackRhoT_apply]; exact hp hlt, ?_⟩
    rw [hρ1 hr2 q hqE]
    exact lt_of_lt_of_le one_pos hρ
  -- the datum
  have hdatum : ∀ t ∈ Icc u v, ContDiffAt ℝ (⊤ : ℕ∞) φΓ t ∧ φ (t, t) = φΓ t ∧
      partialU D φ (t, t) = 1 / 2 * deriv φΓ t ∧ partialV D φ (t, t) = 1 / 2 * deriv φΓ t := by
    intro t ht
    obtain ⟨a, b, c, d, -⟩ := hdata t ⟨by linarith [ht.1], le_rfl, by linarith [ht.2]⟩
    exact ⟨a, b, c, d⟩
  have hsolE : ScalarEnergySolution u v (pullbackRhoT r) (pullbackRhoT φ) φΓ := by
    refine ⟨?_, fun q hq => (hrpos q hq).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hrt2.of_le (by norm_num)).mono hKOE)
    · intro q hq
      rw [(hpartO hrt2 q hq).1]
      exact (hrpos q hq).2
    · exact ((hφt2.of_le (by norm_num)).mono (hKE))
    · exact hφt2.mono hKOE
    · intro q hq
      have hqE : q ∈ E := hKOE hq
      have hr := (hrpos q hq)
      have hrne : pullbackRhoT r q ≠ 0 := hr.1.ne'
      have h1q := h1 q hqE
      have hUU := partialUU_mono hKOE hE hKO hφt2 hq
      rw [(hpartO hrt2 q hq).1, (hpartO hrt2 q hq).2, (hpartO hφt2 q hq).1,
        (hpartO hφt2 q hq).2, hUU.1, hUU.2]
      field_simp
      linear_combination h1q
    · intro t ht
      have h := (hdatum t ht).1
      exact ((h.of_le (by exact_mod_cast le_top)).contDiffWithinAt)
    · intro t ht
      have h := (hdatum t ht).2.1
      rw [pullbackRhoT_apply, rhoTInv_zero]; exact h
    · intro t ht
      have hq : ((0 : ℝ), t) ∈ energyTrapezoid u v := ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
      obtain ⟨-, -, hu, hvv⟩ := hdatum t ht
      have hqE : ((0 : ℝ), t) ∈ E := hKE hq
      rw [(hpart hφt2 _ hq).1, hρ1 hφ2 _ hqE, rhoTInv_zero, hu, hvv, sub_self]
  have key := locexE_energyEstimate huv' hsolE hρ0 hρ
  have hR0 : ∀ t ∈ Icc u v, pullbackRhoT r (0, t) = 0 := fun t ht => by
    rw [pullbackRhoT_apply, rhoTInv_zero]
    exact hrz t ⟨by linarith [ht.1], le_rfl, by linarith [ht.2]⟩
  have hmemK : ∀ ρ ∈ Icc 0 ρ', ∀ t ∈ Icc (u + ρ) (v - ρ), (ρ, t) ∈ energyTrapezoid u v :=
    fun ρ hρm t ht => ⟨hρm.1, ht.1, ht.2⟩
  have hdens : ∀ q ∈ energyTrapezoid u v, q.1 = 0 ∨ q ∈ energyOffCentre u v ∧ True := by
    intro q hq
    rcases hq.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨⟨hq, h⟩, trivial⟩
  have habs : ∀ q ∈ energyTrapezoid u v, absorptionDensity (energyOffCentre u v) (pullbackRhoT r)
      (pullbackRhoT φ) q =
      partialU E (pullbackRhoT r) q / pullbackRhoT r q * partialU E (pullbackRhoT φ) q ^ 2 := by
    intro q hq
    rcases hdens q hq with h | ⟨hqo, -⟩
    · have : pullbackRhoT r q = 0 := by
        have h' : q = (0, q.2) := Prod.ext h rfl
        rw [h']; exact hR0 q.2 ⟨by linarith [hq.2.1, h], by linarith [hq.2.2, h]⟩
      simp [absorptionDensity, this]
    · unfold absorptionDensity
      rw [(hpartO hrt2 q hqo).1, (hpartO hφt2 q hqo).1]
  have hforc : ∀ q ∈ energyTrapezoid u v, forcingDensity (energyOffCentre u v) (pullbackRhoT r)
      (pullbackRhoT φ) q =
      partialV E (pullbackRhoT r) q ^ 2 /
          (pullbackRhoT r q * partialU E (pullbackRhoT r) q) *
        partialV E (pullbackRhoT φ) q ^ 2 := by
    intro q hq
    rcases hdens q hq with h | ⟨hqo, -⟩
    · have : pullbackRhoT r q = 0 := by
        have h' : q = (0, q.2) := Prod.ext h rfl
        rw [h']; exact hR0 q.2 ⟨by linarith [hq.2.1, h], by linarith [hq.2.2, h]⟩
      simp [forcingDensity, this]
    · unfold forcingDensity
      rw [(hpartO hrt2 q hqo).1, (hpartO hrt2 q hqo).2, (hpartO hφt2 q hqo).2]
  have eS : sliceEnergy (energyTrapezoid u v) (pullbackRhoT φ) u v ρ' =
      ∫⁻ t in Icc (u + ρ') (v - ρ'), ENNReal.ofReal
        (partialU E (pullbackRhoT φ) (ρ', t) ^ 2 + partialV E (pullbackRhoT φ) (ρ', t) ^ 2) := by
    unfold sliceEnergy
    refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    have hq : (ρ', t) ∈ energyTrapezoid u v := ⟨hρ0, ht.1, ht.2⟩
    unfold energyDensity
    rw [(hpart hφt2 _ hq).1, (hpart hφt2 _ hq).2]
  have eA : extendedBulk (absorptionDensity (energyOffCentre u v) (pullbackRhoT r)
      (pullbackRhoT φ)) u v ρ' =
      ∫⁻ ρ in Icc 0 ρ', ∫⁻ t in Icc (u + ρ) (v - ρ), ENNReal.ofReal
        (partialU E (pullbackRhoT r) (ρ, t) / pullbackRhoT r (ρ, t) *
          partialU E (pullbackRhoT φ) (ρ, t) ^ 2) := by
    unfold extendedBulk
    refine setLIntegral_congr_fun measurableSet_Icc (fun ρ hρm => ?_)
    refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    rw [habs _ (hmemK ρ hρm t ht)]
  have eF : extendedBulk (forcingDensity (energyOffCentre u v) (pullbackRhoT r)
      (pullbackRhoT φ)) u v ρ' =
      ∫⁻ ρ in Icc 0 ρ', ∫⁻ t in Icc (u + ρ) (v - ρ), ENNReal.ofReal
        (partialV E (pullbackRhoT r) (ρ, t) ^ 2 /
            (pullbackRhoT r (ρ, t) * partialU E (pullbackRhoT r) (ρ, t)) *
          partialV E (pullbackRhoT φ) (ρ, t) ^ 2) := by
    unfold extendedBulk
    refine setLIntegral_congr_fun measurableSet_Icc (fun ρ hρm => ?_)
    refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    rw [hforc _ (hmemK ρ hρm t ht)]
  have eL : (∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal (leftNullDensity u v (pullbackRhoT φ) ρ)) =
      ∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal
        ((partialV E (pullbackRhoT φ) (ρ, u + ρ) + partialU E (pullbackRhoT φ) (ρ, u + ρ)) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Icc (fun ρ hρm => ?_)
    have hq : (ρ, u + ρ) ∈ energyTrapezoid u v := ⟨hρm.1, le_rfl, by linarith [hρm.2]⟩
    unfold leftNullDensity
    rw [(hpart hφt2 _ hq).1, (hpart hφt2 _ hq).2]
  have eR : (∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal (rightNullDensity u v (pullbackRhoT φ) ρ)) =
      ∫⁻ ρ in Icc 0 ρ', ENNReal.ofReal
        ((partialV E (pullbackRhoT φ) (ρ, v - ρ) - partialU E (pullbackRhoT φ) (ρ, v - ρ)) ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Icc (fun ρ hρm => ?_)
    have hq : (ρ, v - ρ) ∈ energyTrapezoid u v := ⟨hρm.1, by linarith [hρm.2], le_rfl⟩
    unfold rightNullDensity
    rw [(hpart hφt2 _ hq).1, (hpart hφt2 _ hq).2]
  have eD : (∫⁻ t in Icc u v, ENNReal.ofReal (derivWithin φΓ (Icc u v) t ^ 2)) =
      ∫⁻ t in Icc u v, ENNReal.ofReal (deriv φΓ t ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    have hd : DifferentiableAt ℝ φΓ t :=
      ((hdatum t ht).1).differentiableAt (by simp)
    rw [hd.derivWithin (uniqueDiffOn_Icc huv' t ht)]
  rw [eS, eA, eL, eR, eD, eF] at key
  exact key

end CriticalCollapse.SmallB151

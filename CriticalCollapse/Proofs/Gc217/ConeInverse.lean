module

public import CriticalCollapse.Proofs.Gc217.ConeSecond

@[expose] public section

/-!
# The inverse cone gauge `χ = Ψ⁻¹` on the vertex cone (CTX-GC(c))

Source: L.690-691, L.705-706 (proof step 5: `χ := Ψ⁻¹`, with
`(d∘χ)′ = d′(χ)χ′`), step 0 L.664-670. In the translated cone variable `x ∈ [0, Ψ(u₁+ℓ)−u₁]`
we write `χ̃(x) := χ(u₁+x) − u₁`, so that the `Ctx202.cnConeData` is `d ∘ χ̃` with
`d = Ctx202.modelConeData φ u₁`.
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC(c), inverse gauge facts: on the barred
cone interval, `χ̃(x) = χ(u₁+x) − u₁` maps `[0,len]` to `[0,ℓ]`, fixes `0`, has within-interval
derivative `q(x) = Ψ′(χ(u₁+x))⁻¹ ∈ [(2K)⁻¹, K/2]` which is Lipschitz with constant
`(K²/4)(2G)(K/2)`, is bi-Lipschitz (`|x−y| ≤ 2K|χ̃x−χ̃y|`, `|χ̃x−χ̃y| ≤ (K/2)|x−y|`),
`d^cn = d ∘ χ̃` there, and `0 < len ≤ 2Kℓ`. Here `G = |geometryBound K a |Λ||` (step 0). -/
theorem coneInverse_facts {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let χ := Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))
    let len := cnConeLength r u₁ ℓ
    let q := fun x => (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (χ (u₁+x)))⁻¹
    let G := |geometryBound K a (|Λ|)|
    0 < len ∧ len ≤ 2*K*ℓ ∧ χ (u₁+0) - u₁ = 0 ∧
    MapsTo (fun x => χ (u₁+x) - u₁) (Icc 0 len) (Icc 0 ℓ) ∧
    (∀ x ∈ Icc 0 len, cnConeData r φ u₁ ℓ x = modelConeData φ u₁ (χ (u₁+x) - u₁)) ∧
    (∀ x ∈ Icc 0 len, HasDerivWithinAt (fun x => χ (u₁+x) - u₁) (q x) (Icc 0 len) x) ∧
    (∀ x ∈ Icc 0 len, (2*K)⁻¹ ≤ q x ∧ q x ≤ K/2) ∧
    (∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len, |q x - q y| ≤ K^2/4*(2*G)*(K/2) * |x-y|) ∧
    (∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len,
      |x-y| ≤ 2*K * abs ((χ (u₁+x) - u₁) - (χ (u₁+y) - u₁)) ∧
      abs ((χ (u₁+x) - u₁) - (χ (u₁+y) - u₁)) ≤ K/2 * |x-y|) := by
  intro χ len q G
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  let J := Icc u₁ (u₁+len)
  have hcb : u₁ < u₁+ℓ := by linarith
  have hK : 0 < K := by
    have hp := hsub (show (u₁,u₁) ∈ centreTriangle u₁ (u₁+ℓ) from ⟨le_rfl,le_rfl,hcb.le⟩)
    exact (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ hp.2.2.2).trans_le (hb.lapseUpper _ hp)
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hΨ,hfix,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ χ I (Ψ '' I) at hΨ
  change Ψ u₁ = u₁ at hfix
  obtain ⟨-, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  change ∀ t ∈ I, derivWithin Ψ I t = 2*partialV D r (t,t) ∧
      2/K ≤ derivWithin Ψ I t ∧ derivWithin Ψ I t ≤ 2*K at hd1
  change ∀ t ∈ I, derivWithin (derivWithin Ψ I) I t = 2*partialV D (partialV D (r)) (t,t) ∧
      |derivWithin (derivWithin Ψ I) I t| ≤ 2*G at hd2
  have he : u₁+len = Ψ (u₁+ℓ) := by dsimp [len, Ψ, cnConeLength]; ring
  have him : Ψ '' I = J := by
    have hh := hΨ.contDiffOn.continuousOn.image_Icc_of_monotoneOn hcb.le hΨ.strictMonoOn.monotoneOn
    simpa only [hfix, ← he] using hh
  rw [him] at hΨ
  have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
  have hinv0 : χ u₁ = u₁ := by have hh := hΨ.leftInvOn h0; rwa [hfix] at hh
  -- Lipschitz bound of Ψ
  have hΨd : ∀ t ∈ I, HasDerivWithinAt Ψ (derivWithin Ψ I t) I t := fun t ht =>
    hΨ.hasDerivWithinAt (by norm_num) ht
  have hΨlip : ∀ s ∈ I, ∀ t ∈ I, |Ψ s - Ψ t| ≤ 2*K * |s-t| := fun s hs t ht =>
    lipschitz_of_deriv_bound hΨd (fun t ht => by
      rw [abs_of_pos ((by positivity : (0:ℝ) < 2/K).trans_le (hd1 t ht).2.1)]
      exact (hd1 t ht).2.2) hs ht
  have hlenpos : 0 < len := by
    have := hΨ.strictMonoOn h0 ⟨hcb.le, le_rfl⟩ hcb
    rw [hfix, ← he] at this; linarith
  have hlenle : len ≤ 2*K*ℓ := by
    have := hΨlip (u₁+ℓ) ⟨hcb.le, le_rfl⟩ u₁ h0
    rw [hfix, ← he, show u₁+len-u₁ = len by ring, show u₁+ℓ-u₁ = ℓ by ring,
      abs_of_pos hlenpos, abs_of_pos hℓ] at this
    exact this
  have hJ (x : ℝ) (hx : x ∈ Icc 0 len) : u₁+x ∈ J := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- derivative of χ
  have hχd : ∀ w ∈ J, HasDerivWithinAt χ (derivWithin Ψ I (χ w))⁻¹ J w := by
    intro w hw
    have hh := hΨ.symm.hasDerivWithinAt (by norm_num) hw
    rwa [hΨ.derivWithin_inv_eq (by norm_num) hw] at hh
  have hqb : ∀ w ∈ J, (2*K)⁻¹ ≤ (derivWithin Ψ I (χ w))⁻¹ ∧ (derivWithin Ψ I (χ w))⁻¹ ≤ K/2 := by
    intro w hw
    have hχw := hΨ.mapsTo_inv hw
    have hlo := (hd1 _ hχw).2.1
    have hhi := (hd1 _ hχw).2.2
    have hpos : 0 < derivWithin Ψ I (χ w) := (by positivity : (0:ℝ) < 2/K).trans_le hlo
    constructor
    · exact inv_anti₀ hpos hhi
    · have := inv_anti₀ (by positivity : (0:ℝ) < 2/K) hlo
      rwa [inv_div] at this
  have hχlip : ∀ s ∈ J, ∀ t ∈ J, |χ s - χ t| ≤ K/2 * |s-t| := fun s hs t ht =>
    lipschitz_of_deriv_bound hχd (fun w hw => by
      rw [abs_of_pos ((by positivity : (0:ℝ) < (2*K)⁻¹).trans_le (hqb w hw).1)]
      exact (hqb w hw).2) hs ht
  have hχlow : ∀ s ∈ J, ∀ t ∈ J, |s-t| ≤ 2*K * |χ s - χ t| := by
    intro s hs t ht
    have := hΨlip (χ s) (hΨ.mapsTo_inv hs) (χ t) (hΨ.mapsTo_inv ht)
    rwa [hΨ.rightInvOn hs, hΨ.rightInvOn ht] at this
  -- Lipschitz bound of Ψ′
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨ.contDiffOn (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  have hΨ1lip : ∀ s ∈ I, ∀ t ∈ I, |derivWithin Ψ I s - derivWithin Ψ I t| ≤ 2*G * |s-t| :=
    fun s hs t ht => lipschitz_of_deriv_bound hΨ1d (fun t ht => (hd2 t ht).2) hs ht
  refine ⟨hlenpos, hlenle, by simp [hinv0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hm := hΨ.mapsTo_inv (hJ x hx)
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · intro x hx
    show φ (u₁, χ (u₁+x)) = φ (u₁, u₁ + (χ (u₁+x) - u₁))
    rw [add_sub_cancel]
  · intro x hx
    have hsh : HasDerivWithinAt (fun x : ℝ => u₁+x) 1 (Icc 0 len) x :=
      (hasDerivWithinAt_id x _).const_add u₁
    have hh := ((hχd _ (hJ x hx)).comp x hsh (fun y hy => hJ y hy)).sub_const u₁
    have hh' : HasDerivWithinAt (fun x => χ (u₁+x) - u₁)
        ((derivWithin Ψ I (χ (u₁+x)))⁻¹ * 1) (Icc 0 len) x := hh
    rw [mul_one] at hh'
    exact hh'
  · intro x hx
    exact hqb _ (hJ x hx)
  · intro x hx y hy
    have hpx := (hqb _ (hJ x hx))
    have hpy := (hqb _ (hJ y hy))
    have hax := hΨ.mapsTo_inv (hJ x hx)
    have hay := hΨ.mapsTo_inv (hJ y hy)
    set A := derivWithin Ψ I (χ (u₁+x))
    set B := derivWithin Ψ I (χ (u₁+y))
    have hA : 0 < A := (by positivity : (0:ℝ) < 2/K).trans_le (hd1 _ hax).2.1
    have hB : 0 < B := (by positivity : (0:ℝ) < 2/K).trans_le (hd1 _ hay).2.1
    have hid : A⁻¹ - B⁻¹ = A⁻¹ * B⁻¹ * (B - A) := by field_simp
    have h1 : |B - A| ≤ 2*G*(K/2 * |x-y|) := by
      have := hΨ1lip _ hay _ hax
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := hχlip _ (hJ y hy) _ (hJ x hx)
      rwa [show u₁+y-(u₁+x) = -(x-y) by ring, abs_neg] at this
    change |A⁻¹ - B⁻¹| ≤ _
    rw [hid, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hA), abs_of_pos (inv_pos.mpr hB)]
    calc A⁻¹ * B⁻¹ * |B - A| ≤ (K/2) * (K/2) * (2*G*(K/2 * |x-y|)) := by
          gcongr
          · exact hpx.2
          · exact hpy.2
      _ = K^2/4*(2*G)*(K/2) * |x-y| := by ring
  · intro x hx y hy
    have h1 := hχlow _ (hJ x hx) _ (hJ y hy)
    have h2 := hχlip _ (hJ x hx) _ (hJ y hy)
    rw [show u₁+x-(u₁+y) = x-y by ring] at h1 h2
    rw [show χ (u₁+x) - u₁ - (χ (u₁+y) - u₁) = χ (u₁+x) - χ (u₁+y) by ring]
    exact ⟨h1, h2⟩

end CriticalCollapse.Gc217

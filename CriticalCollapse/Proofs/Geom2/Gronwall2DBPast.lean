module

public import Mathlib
public import CriticalCollapse.Proofs.Geom.BPastM

@[expose] public section

namespace CriticalCollapse
namespace Geom2

open Geom

/-- (2.1(v)), used at L.334: `u_Z(q)`, the infimum of the `Z`-part
`{u ≥ u_q : (u, ξ_q) ∈ Z}` of the `+u` ray of `q`. -/
noncomputable def uZ (Z : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  sInf {u | q.1 ≤ u ∧ ((u, q.2) : ℝ × ℝ) ∈ Z}

/-- (2.1(v)), used at L.334: `ξ_Z(q)`, the supremum of the `Z`-part
`{ξ ≤ ξ_q : (u_q, ξ) ∈ Z}` of the `-ξ` ray of `q`. -/
noncomputable def xiZ (Z : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ :=
  sSup {ξ | ξ ≤ q.2 ∧ ((q.1, ξ) : ℝ × ℝ) ∈ Z}

/--: `T(q) := (Ū - u_q) + (ξ_q - Ξ)`. -/
def tG2 (Ubar Xi : ℝ) (q : ℝ × ℝ) : ℝ := (Ubar - q.1) + (q.2 - Xi)

theorem continuous_tG2 (Ubar Xi : ℝ) : Continuous (tG2 Ubar Xi) := by
  unfold tG2; fun_prop

/-- `κ ∫_a^b e^{4κ(T - (x - a))} dx ≤ e^{4κT}/4`. -/
theorem kappa_integral_exp_u_le {κ T a b : ℝ} (hκ : 0 < κ) (_hab : a ≤ b) :
    κ * ∫ x in a..b, Real.exp (4 * κ * (T - (x - a))) ≤ Real.exp (4 * κ * T) / 4 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun x => -Real.exp (4 * κ * (T - (x - a))) / (4 * κ))
      (Real.exp (4 * κ * (T - (x - a)))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => 4 * κ * (T - (x - a))) (4 * κ * (0 - (1 - 0))) x :=
      ((hasDerivAt_const x T).sub ((hasDerivAt_id x).sub (hasDerivAt_const x a))).const_mul
        (4 * κ)
    have h2 := (h1.exp.neg).div_const (4 * κ)
    convert h2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => Real.exp (4 * κ * (T - (x - a)))) MeasureTheory.volume
      a b := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have he : 0 < Real.exp (4 * κ * (T - (b - a))) := Real.exp_pos _
  simp only [sub_self, sub_zero]
  have : κ * (-Real.exp (4 * κ * (T - (b - a))) / (4 * κ) - -Real.exp (4 * κ * T) / (4 * κ)) =
      (Real.exp (4 * κ * T) - Real.exp (4 * κ * (T - (b - a)))) / 4 := by
    field_simp; ring
  rw [this]
  linarith

/-- `κ ∫_c^d e^{4κ(T - (d - x))} dx ≤ e^{4κT}/4`. -/
theorem kappa_integral_exp_xi_le {κ T c d : ℝ} (hκ : 0 < κ) (_hcd : c ≤ d) :
    κ * ∫ x in c..d, Real.exp (4 * κ * (T - (d - x))) ≤ Real.exp (4 * κ * T) / 4 := by
  have hderiv : ∀ x ∈ Set.uIcc c d, HasDerivAt
      (fun x => Real.exp (4 * κ * (T - (d - x))) / (4 * κ))
      (Real.exp (4 * κ * (T - (d - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => 4 * κ * (T - (d - x))) (4 * κ * (0 - (0 - 1))) x :=
      ((hasDerivAt_const x T).sub ((hasDerivAt_const x d).sub (hasDerivAt_id x))).const_mul
        (4 * κ)
    have h2 := h1.exp.div_const (4 * κ)
    convert h2 using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => Real.exp (4 * κ * (T - (d - x)))) MeasureTheory.volume
      c d := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have he : 0 < Real.exp (4 * κ * (T - (d - c))) := Real.exp_pos _
  simp only [sub_self, sub_zero]
  have : κ * (Real.exp (4 * κ * T) / (4 * κ) - Real.exp (4 * κ * (T - (d - c))) / (4 * κ)) =
      (Real.exp (4 * κ * T) - Real.exp (4 * κ * (T - (d - c)))) / 4 := by
    field_simp
  rw [this]
  linarith

/-- Core of GT-CONT-G2 for an abstract compact `K` whose b-past sets
have the ray property 2.1(v): every `w` satisfying the hypotheses obeys
`w < (B/2) e^{4κT}` on `S` for every `B > 4A`. -/
theorem gronwall2D_bPast_strict {K S Z : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {A κ Ubar Xi : ℝ}
    (hK : IsCompact K) (hS : IsBPast K S)
    (hT0 : ∀ q ∈ K, q.1 ≤ Ubar ∧ Xi ≤ q.2)
    (hrayU : ∀ q ∈ S \ Z, q.1 ≤ uZ Z q ∧ ∀ u, q.1 ≤ u → u ≤ uZ Z q → ((u, q.2) : ℝ × ℝ) ∈ S)
    (hrayX : ∀ q ∈ S \ Z, xiZ Z q ≤ q.2 ∧ ∀ ξ, xiZ Z q ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S)
    (hwc : ContinuousOn w S) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hZ : ∀ q ∈ Z, w q ≤ A)
    (hint : ∀ q ∈ S \ Z, w q ≤ A + κ * (∫ u in q.1..uZ Z q, w (u, q.2)) +
      κ * ∫ ξ in xiZ Z q..q.2, w (q.1, ξ))
    {B : ℝ} (hB : 4 * A < B) :
    ∀ q ∈ S, w q < B / 2 * Real.exp (4 * κ * tG2 Ubar Xi q) := by
  intro q0 hq0
  by_contra hcon
  push Not at hcon
  set C := bCone q0 ∩ K with hCdef
  have hCS : C ⊆ S := fun x hx => hS.2 q0 hq0 x hx.2 hx.1
  have hCc : IsCompact C := hK.inter_left (isClosed_bCone q0)
  set f : ℝ × ℝ → ℝ := fun q => w q - B / 2 * Real.exp (4 * κ * tG2 Ubar Xi q) with hf
  have hfc : ContinuousOn f C := by
    apply (hwc.mono hCS).sub
    exact (Continuous.continuousOn (by have := continuous_tG2 Ubar Xi; fun_prop))
  set V := C ∩ f ⁻¹' Set.Ici 0 with hVdef
  have hVcl : IsClosed V := hfc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Ici
  have hVc : IsCompact V := hCc.of_isClosed_subset hVcl Set.inter_subset_left
  have hq0V : q0 ∈ V := ⟨⟨⟨le_rfl, le_rfl⟩, hS.1 hq0⟩, by show (0:ℝ) ≤ w q0 - _; linarith⟩
  obtain ⟨qs, hqsV, hmin⟩ := hVc.exists_isMinOn ⟨q0, hq0V⟩
    ((continuous_tG2 Ubar Xi).continuousOn)
  have hqsS : qs ∈ S := hCS hqsV.1
  have hqsK : qs ∈ K := hqsV.1.2
  have hqsw : B / 2 * Real.exp (4 * κ * tG2 Ubar Xi qs) ≤ w qs := by
    have := hqsV.2; change (0:ℝ) ≤ w qs - _ at this; linarith
  set E := Real.exp (4 * κ * tG2 Ubar Xi qs) with hE
  have hT0s : 0 ≤ tG2 Ubar Xi qs := by
    obtain ⟨h1, h2⟩ := hT0 qs hqsK; unfold tG2; linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hBpos : 0 < B := by linarith
  have hA4 : A < B / 4 * E := by
    have := mul_le_mul_of_nonneg_left hE1 (by linarith : (0:ℝ) ≤ B / 4)
    linarith
  have hBE : 0 < B / 4 * E := by positivity
  have hqsZ : qs ∉ Z := by
    intro hz
    have := hZ qs hz
    linarith
  have hqsSZ : qs ∈ S \ Z := ⟨hqsS, hqsZ⟩
  -- points of `V` have `T ≥ T(q*)`; so off `q*` on its rays `w < W/2`.
  have hoff : ∀ p ∈ S, bLe p qs → tG2 Ubar Xi p < tG2 Ubar Xi qs →
      w p < B / 2 * Real.exp (4 * κ * tG2 Ubar Xi p) := by
    intro p hpS hpb hpT
    by_contra hp
    push Not at hp
    have hpV : p ∈ V := by
      refine ⟨⟨⟨le_trans hqsV.1.1.1 hpb.1, le_trans hpb.2 hqsV.1.1.2⟩, hS.1 hpS⟩, ?_⟩
      show (0:ℝ) ≤ w p - _; linarith
    have := hmin hpV
    simp only [Set.mem_ofPred_eq] at this
    linarith
  -- the `+u` ray
  obtain ⟨hu1, hu2⟩ := hrayU qs hqsSZ
  have hIu : κ * (∫ u in qs.1..uZ Z qs, w (u, qs.2)) ≤ B / 2 * (E / 4) := by
    have hcont : ContinuousOn (fun u => w (u, qs.2)) (Set.uIcc qs.1 (uZ Z qs)) := by
      rw [Set.uIcc_of_le hu1]
      refine hwc.comp (by fun_prop) (fun u hu => hu2 u hu.1 hu.2)
    have hle : (∫ u in qs.1..uZ Z qs, w (u, qs.2)) ≤
        ∫ u in qs.1..uZ Z qs, B / 2 * Real.exp (4 * κ * (tG2 Ubar Xi qs - (u - qs.1))) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hu1 hcont.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu => ?_)
      have hT : tG2 Ubar Xi ((u, qs.2) : ℝ × ℝ) = tG2 Ubar Xi qs - (u - qs.1) := by
        unfold tG2; ring
      rw [← hT]
      refine (hoff _ (hu2 u hu.1.le hu.2.le) ⟨hu.1.le, le_rfl⟩ ?_).le
      rw [hT]; linarith [hu.1]
    rw [intervalIntegral.integral_const_mul] at hle
    have := kappa_integral_exp_u_le (T := tG2 Ubar Xi qs) hκ hu1
    have hB0 : 0 ≤ B / 2 := by linarith
    calc κ * (∫ u in qs.1..uZ Z qs, w (u, qs.2))
        ≤ κ * (B / 2 * ∫ u in qs.1..uZ Z qs,
            Real.exp (4 * κ * (tG2 Ubar Xi qs - (u - qs.1)))) :=
          mul_le_mul_of_nonneg_left hle hκ.le
      _ = B / 2 * (κ * ∫ u in qs.1..uZ Z qs,
            Real.exp (4 * κ * (tG2 Ubar Xi qs - (u - qs.1)))) := by ring
      _ ≤ B / 2 * (E / 4) := mul_le_mul_of_nonneg_left this hB0
  -- the `-ξ` ray
  obtain ⟨hx1, hx2⟩ := hrayX qs hqsSZ
  have hIx : κ * (∫ ξ in xiZ Z qs..qs.2, w (qs.1, ξ)) ≤ B / 2 * (E / 4) := by
    have hcont : ContinuousOn (fun ξ => w (qs.1, ξ)) (Set.uIcc (xiZ Z qs) qs.2) := by
      rw [Set.uIcc_of_le hx1]
      refine hwc.comp (by fun_prop) (fun ξ hξ => hx2 ξ hξ.1 hξ.2)
    have hle : (∫ ξ in xiZ Z qs..qs.2, w (qs.1, ξ)) ≤
        ∫ ξ in xiZ Z qs..qs.2, B / 2 * Real.exp (4 * κ * (tG2 Ubar Xi qs - (qs.2 - ξ))) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hx1 hcont.intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun ξ hξ => ?_)
      have hT : tG2 Ubar Xi ((qs.1, ξ) : ℝ × ℝ) = tG2 Ubar Xi qs - (qs.2 - ξ) := by
        unfold tG2; ring
      rw [← hT]
      refine (hoff _ (hx2 ξ hξ.1.le hξ.2.le) ⟨le_rfl, hξ.2.le⟩ ?_).le
      rw [hT]; linarith [hξ.2]
    rw [intervalIntegral.integral_const_mul] at hle
    have := kappa_integral_exp_xi_le (T := tG2 Ubar Xi qs) hκ hx1
    have hB0 : 0 ≤ B / 2 := by linarith
    calc κ * (∫ ξ in xiZ Z qs..qs.2, w (qs.1, ξ))
        ≤ κ * (B / 2 * ∫ ξ in xiZ Z qs..qs.2,
            Real.exp (4 * κ * (tG2 Ubar Xi qs - (qs.2 - ξ)))) :=
          mul_le_mul_of_nonneg_left hle hκ.le
      _ = B / 2 * (κ * ∫ ξ in xiZ Z qs..qs.2,
            Real.exp (4 * κ * (tG2 Ubar Xi qs - (qs.2 - ξ)))) := by ring
      _ ≤ B / 2 * (E / 4) := mul_le_mul_of_nonneg_left this hB0
  have := hint qs hqsSZ
  have : w qs < B / 2 * E := by linarith
  linarith

/-- Core of GT-CONT-G2, non-strict form: `w ≤ 2A e^{4κΔ}` on `S`. -/
theorem gronwall2D_bPast_core {K S Z : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {A κ Ubar Xi Δ : ℝ}
    (hK : IsCompact K) (hS : IsBPast K S)
    (hT0 : ∀ q ∈ K, q.1 ≤ Ubar ∧ Xi ≤ q.2) (hTΔ : ∀ q ∈ K, tG2 Ubar Xi q ≤ Δ)
    (hrayU : ∀ q ∈ S \ Z, q.1 ≤ uZ Z q ∧ ∀ u, q.1 ≤ u → u ≤ uZ Z q → ((u, q.2) : ℝ × ℝ) ∈ S)
    (hrayX : ∀ q ∈ S \ Z, xiZ Z q ≤ q.2 ∧ ∀ ξ, xiZ Z q ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S)
    (hwc : ContinuousOn w S) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hZ : ∀ q ∈ Z, w q ≤ A)
    (hint : ∀ q ∈ S \ Z, w q ≤ A + κ * (∫ u in q.1..uZ Z q, w (u, q.2)) +
      κ * ∫ ξ in xiZ Z q..q.2, w (q.1, ξ)) :
    ∀ q ∈ S, w q ≤ 2 * A * Real.exp (4 * κ * Δ) := by
  intro q hq
  set E := Real.exp (4 * κ * tG2 Ubar Xi q) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have h1 : w q ≤ 2 * A * E := by
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    have hB : 4 * A < 4 * A + 2 * ε / E := by
      have : 0 < 2 * ε / E := by positivity
      linarith
    have := gronwall2D_bPast_strict hK hS hT0 hrayU hrayX hwc hA hκ hZ hint hB q hq
    have heq : (4 * A + 2 * ε / E) / 2 * E = 2 * A * E + ε := by
      field_simp; ring
    rw [← hE, heq] at this
    exact this
  have h2 : E ≤ Real.exp (4 * κ * Δ) := by
    apply Real.exp_le_exp.mpr
    have := hTΔ q (hS.1 hq)
    nlinarith
  calc w q ≤ 2 * A * E := h1
    _ ≤ 2 * A * Real.exp (4 * κ * Δ) := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- Ray property 2.1(v) in terms of `u_Z`: if the `+u` ray of `q` up to `u_e ≥ u_q` lies in `S`
and its endpoint lies in `Z`, then `u_q ≤ u_Z(q)` and `[u_q, u_Z(q)] × {ξ_q} ⊆ S`. -/
theorem rayU_of_endpoint {S Z : Set (ℝ × ℝ)} {q : ℝ × ℝ} {uE : ℝ} (hqu : q.1 ≤ uE)
    (huE : ((uE, q.2) : ℝ × ℝ) ∈ Z) (hray : ∀ u, q.1 ≤ u → u ≤ uE → ((u, q.2) : ℝ × ℝ) ∈ S) :
    q.1 ≤ uZ Z q ∧ ∀ u, q.1 ≤ u → u ≤ uZ Z q → ((u, q.2) : ℝ × ℝ) ∈ S := by
  have hne : ({u | q.1 ≤ u ∧ ((u, q.2) : ℝ × ℝ) ∈ Z}).Nonempty := ⟨uE, hqu, huE⟩
  have hbdd : BddBelow {u | q.1 ≤ u ∧ ((u, q.2) : ℝ × ℝ) ∈ Z} := ⟨q.1, fun u hu => hu.1⟩
  have h1 : q.1 ≤ uZ Z q := le_csInf hne (fun u hu => hu.1)
  have h2 : uZ Z q ≤ uE := csInf_le hbdd ⟨hqu, huE⟩
  exact ⟨h1, fun u hu1 hu2 => hray u hu1 (le_trans hu2 h2)⟩

/-- Ray property 2.1(v) in terms of `ξ_Z`: if the `-ξ` ray of `q` down to `ξ_e ≤ ξ_q` lies in
`S` and its endpoint lies in `Z`, then `ξ_Z(q) ≤ ξ_q` and `{u_q} × [ξ_Z(q), ξ_q] ⊆ S`. -/
theorem rayX_of_endpoint {S Z : Set (ℝ × ℝ)} {q : ℝ × ℝ} {ξE : ℝ} (hqx : ξE ≤ q.2)
    (hxE : ((q.1, ξE) : ℝ × ℝ) ∈ Z) (hray : ∀ ξ, ξE ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S) :
    xiZ Z q ≤ q.2 ∧ ∀ ξ, xiZ Z q ≤ ξ → ξ ≤ q.2 → ((q.1, ξ) : ℝ × ℝ) ∈ S := by
  have hne : ({ξ | ξ ≤ q.2 ∧ ((q.1, ξ) : ℝ × ℝ) ∈ Z}).Nonempty := ⟨ξE, hqx, hxE⟩
  have hbdd : BddAbove {ξ | ξ ≤ q.2 ∧ ((q.1, ξ) : ℝ × ℝ) ∈ Z} := ⟨q.2, fun ξ hξ => hξ.1⟩
  have h1 : xiZ Z q ≤ q.2 := csSup_le hne (fun ξ hξ => hξ.1)
  have h2 : ξE ≤ xiZ Z q := le_csSup hbdd ⟨hqx, hxE⟩
  exact ⟨h1, fun ξ hξ1 hξ2 => hray ξ (le_trans h2 hξ1) hξ2⟩

/-- Graph node GT-CONT-G2, type R (`K = K_R = [u₁,u₂] × [ξ₁,ξ₂]`,
`𝔇 = 𝔇_R`, `Ū = u₂`, `Ξ = ξ₁`, `T(q) = (u₂ - u_q) + (ξ_q - ξ₁)`,
`Δ = max_K T = (u₂ - u₁) + (ξ₂ - ξ₁)`): let `S ⊆ K` be b-past, `Z ⊆ S` b-past with
`𝔇 ∩ S ⊆ Z`, `w : S → [0,∞)` continuous, `A ≥ 0`, `κ > 0`, `w ≤ A` on `Z`, and for every
`q ∈ S \ Z`,
`w(q) ≤ A + κ ∫_{u_q}^{u_Z(q)} w(u, ξ_q) du + κ ∫_{ξ_Z(q)}^{ξ_q} w(u_q, ξ) dξ`.
Then `w ≤ 2A e^{4κΔ}` on `S`. -/
theorem gtContG2_gronwall2D_typeR {u₁ u₂ ξ₁ ξ₂ A κ : ℝ} {S Z : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hS : IsBPast (kR u₁ u₂ ξ₁ ξ₂) S) (hZ : IsBPast (kR u₁ u₂ ξ₁ ξ₂) Z) (hZS : Z ⊆ S)
    (hDZ : dataR u₁ u₂ ξ₁ ξ₂ ∩ S ⊆ Z)
    (_hw0 : ∀ q ∈ S, 0 ≤ w q) (hwc : ContinuousOn w S) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hwZ : ∀ q ∈ Z, w q ≤ A)
    (hint : ∀ q ∈ S \ Z, w q ≤ A + κ * (∫ u in q.1..uZ Z q, w (u, q.2)) +
      κ * ∫ ξ in xiZ Z q..q.2, w (q.1, ξ)) :
    ∀ q ∈ S, w q ≤ 2 * A * Real.exp (4 * κ * ((u₂ - u₁) + (ξ₂ - ξ₁))) := by
  have hBP := (gtContBp_typeR u₁ u₂ ξ₁ ξ₂).2.2.2.2.2 S Z hS hZ hZS hDZ
  refine gronwall2D_bPast_core (isCompact_kR u₁ u₂ ξ₁ ξ₂) hS
    (fun q hq => ⟨hq.1.2, hq.2.1⟩) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_) hwc hA hκ
    hwZ hint
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
    unfold tG2; linarith
  · obtain ⟨hr1, hr2, -, -, -, -⟩ := hBP q hq.1
    have hqK := hS.1 hq.1
    exact rayU_of_endpoint hqK.1.2 hr2.2 hr1
  · obtain ⟨-, -, -, hr4, hr5, -⟩ := hBP q hq.1
    have hqK := hS.1 hq.1
    exact rayX_of_endpoint hqK.2.1 hr5.2 hr4

/-- Graph node GT-CONT-G2, type M
(`K = K_M = {u₁ ≤ u ≤ u_*, u ≤ ξ ≤ X₂}` with `u₁ < u_* < X₂`, `𝔇 = 𝔇_M`, `Ū = u_*`,
`Ξ = min_K ξ = u₁`, `T(q) = (u_* - u_q) + (ξ_q - u₁)`, `Δ = max_K T = (u_* - u₁) + (X₂ - u₁)`):
let `S ⊆ K` be b-past, `Z ⊆ S` b-past with `𝔇 ∩ S ⊆ Z`, `w : S → [0,∞)` continuous, `A ≥ 0`,
`κ > 0`, `w ≤ A` on `Z`, and for every `q ∈ S \ Z`,
`w(q) ≤ A + κ ∫_{u_q}^{u_Z(q)} w(u, ξ_q) du + κ ∫_{ξ_Z(q)}^{ξ_q} w(u_q, ξ) dξ`.
Then `w ≤ 2A e^{4κΔ}` on `S`. -/
theorem gtContG2_gronwall2D_typeM {u₁ uS X₂ A κ : ℝ} (h1 : u₁ < uS) (h2 : uS < X₂)
    {S Z : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hS : IsBPast (kM u₁ uS X₂) S) (hZ : IsBPast (kM u₁ uS X₂) Z) (hZS : Z ⊆ S)
    (hDZ : dataM u₁ uS X₂ ∩ S ⊆ Z)
    (_hw0 : ∀ q ∈ S, 0 ≤ w q) (hwc : ContinuousOn w S) (hA : 0 ≤ A) (hκ : 0 < κ)
    (hwZ : ∀ q ∈ Z, w q ≤ A)
    (hint : ∀ q ∈ S \ Z, w q ≤ A + κ * (∫ u in q.1..uZ Z q, w (u, q.2)) +
      κ * ∫ ξ in xiZ Z q..q.2, w (q.1, ξ)) :
    ∀ q ∈ S, w q ≤ 2 * A * Real.exp (4 * κ * ((uS - u₁) + (X₂ - u₁))) := by
  have hBP := (gtContBp_typeM u₁ uS X₂ h1 h2).2.2.2.2.2 S Z hS hZ hZS hDZ
  refine gronwall2D_bPast_core (isCompact_kM u₁ uS X₂) hS
    (fun q hq => ⟨hq.2.1, le_trans hq.1 hq.2.2.1⟩) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq => ?_) hwc hA hκ hwZ hint
  · obtain ⟨k1, k2, k3, k4⟩ := hq
    unfold tG2; linarith
  · obtain ⟨hr1, hr2, -, -, -, -⟩ := hBP q hq.1
    have hqK := hS.1 hq.1
    exact rayU_of_endpoint (le_min hqK.2.1 hqK.2.2.1) hr2.2 hr1
  · obtain ⟨-, -, -, hr4, hr5, -⟩ := hBP q hq.1
    have hqK := hS.1 hq.1
    exact rayX_of_endpoint hqK.2.2.1 hr5.2 hr4

end Geom2
end CriticalCollapse

module

public import CriticalCollapse.Proofs.LocRi191.StripWidth
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set DoubleNull Goursat GtCore148 LocRi191 O2Chain

set_option autoImplicit false

private noncomputable def edgeLapse (r a f g w z : ℝ) : ℝ :=
  w + (r * f ^ 2 / a) * z + ((2 * r * f * g + a * f ^ 2) / (2 * a)) * z ^ 2 +
    ((r * g ^ 2 + 2 * a * f * g) / (3 * a)) * z ^ 3 + (g ^ 2 / 4) * z ^ 4

private noncomputable def edge (t₀ r a f g w : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (r + a * (t - t₀), edgeLapse r a f g w (t - t₀), f * (t - t₀) + (g / 2) * (t - t₀) ^ 2)

private theorem edge_derivatives {t₀ r a f g w : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => (edge t₀ r a f g w x).1) a t ∧
    HasDerivAt (fun x => (edge t₀ r a f g w x).2.1)
      ((r + a * (t - t₀)) * (f + g * (t - t₀)) ^ 2 / a) t ∧
    HasDerivAt (fun x => (edge t₀ r a f g w x).2.2) (f + g * (t - t₀)) t := by
  have hz : HasDerivAt (fun x => x - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hR : HasDerivAt (fun x => r + a * (x - t₀)) a t := by
    simpa using (hz.const_mul a).const_add r
  have hF : HasDerivAt (fun x => f * (x - t₀) + (g / 2) * (x - t₀) ^ 2)
      (f + g * (t - t₀)) t := by
    convert (hz.const_mul f).add ((hz.pow 2).const_mul (g / 2)) using 1
    ring
  have hL : HasDerivAt (fun x => edgeLapse r a f g w (x - t₀))
      ((r + a * (t - t₀)) * (f + g * (t - t₀)) ^ 2 / a) t := by
    convert (((hz.const_mul (r * f ^ 2 / a)).const_add w).add
      ((hz.pow 2).const_mul ((2 * r * f * g + a * f ^ 2) / (2 * a)))).add
      ((hz.pow 3).const_mul ((r * g ^ 2 + 2 * a * f * g) / (3 * a))) |>.add
      ((hz.pow 4).const_mul (g ^ 2 / 4)) using 1
    · rfl
    · field_simp
      ring
  exact ⟨hR, hL, hF⟩

private theorem edge_contDiff (k : ℕ) (t₀ r a f g w : ℝ) :
    ContDiff ℝ k (edge t₀ r a f g w) := by
  unfold edge edgeLapse
  fun_prop

private theorem edge_tangential {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {t₀ r a f g w t : ℝ} (ha : a ≠ 0) (ht : t ∈ I) :
    derivWithin (fun x => (edge t₀ r a f g w x).1) I t = a ∧
    iteratedDerivWithin 2 (fun x => (edge t₀ r a f g w x).1) I t = 0 ∧
    derivWithin (fun x => (edge t₀ r a f g w x).2.2) I t = f + g * (t - t₀) ∧
    iteratedDerivWithin 2 (fun x => (edge t₀ r a f g w x).2.2) I t = g ∧
    edgeRay I (edge t₀ r a f g w) t = 0 := by
  have hR : EqOn (derivWithin (fun x => (edge t₀ r a f g w x).1) I) (fun _ => a) I :=
    fun x hx => (edge_derivatives ha x).1.hasDerivWithinAt.derivWithin (hI x hx)
  have hF : EqOn (derivWithin (fun x => (edge t₀ r a f g w x).2.2) I)
      (fun x => f + g * (x - t₀)) I :=
    fun x hx => (edge_derivatives ha x).2.2.hasDerivWithinAt.derivWithin (hI x hx)
  have hR₂ : iteratedDerivWithin 2 (fun x => (edge t₀ r a f g w x).1) I t = 0 := by
    simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    rw [derivWithin_congr hR (hR ht)]
    simp
  have hF₂ : iteratedDerivWithin 2 (fun x => (edge t₀ r a f g w x).2.2) I t = g := by
    simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    rw [derivWithin_congr hF (hF ht)]
    have h := (((hasDerivAt_id t).sub_const t₀).const_mul g).const_add f
    simpa using h.hasDerivWithinAt.derivWithin (hI t ht)
  refine ⟨hR ht, hR₂, hF ht, hF₂, ?_⟩
  rw [edgeRay, hR₂, hR ht, hF ht,
    (edge_derivatives ha t).2.1.hasDerivWithinAt.derivWithin (hI t ht)]
  simp only [edge, div_mul_cancel₀ _ ha, zero_sub, neg_add_cancel]

private theorem edge_bounded (t₀ r a f g w : ℝ) (ha : a ≠ 0) :
    ∃ C ≥ 0, ∀ t₁ < t₀, t₀ - 1 ≤ t₁ →
      ∀ t ∈ uIcc t₀ t₁,
        ‖edge t₀ r a f g w t‖ ≤ C ∧ ‖derivWithin (edge t₀ r a f g w) (uIcc t₀ t₁) t‖ ≤ C := by
  let d : ℝ → ℝ × ℝ × ℝ := fun t =>
    (a, (r + a * (t - t₀)) * (f + g * (t - t₀)) ^ 2 / a, f + g * (t - t₀))
  have hd : Continuous d := by dsimp only [d]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀)).exists_bound_of_continuousOn
    (edge_contDiff 1 t₀ r a f g w).continuous.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀ - 1) (b := t₀)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 0 (max C M), le_max_left _ _, fun t₁ ht₁ h1 t ht => ?_⟩
  have hsub : uIcc t₀ t₁ ⊆ Icc (t₀ - 1) t₀ := by
    rw [uIcc_comm, uIcc_of_le ht₁.le]
    exact Icc_subset_Icc_left h1
  obtain ⟨hR, hL, hF⟩ := edge_derivatives (t₀ := t₀) (r := r) (f := f) (g := g) (w := w) ha t
  have hderiv : HasDerivAt (edge t₀ r a f g w) (d t) t := hR.prodMk (hL.prodMk hF)
  rw [hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc_of_ne ht₁.ne' t ht)]
  exact ⟨(hC t (hsub ht)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hM t (hsub ht)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Landed double-null Goursat existence realizes the corner radius,
renormalized lapse, and rescaled scalar jets on a rectangle below the corner. -/
theorem exists_rectangle_with_corner_jets
    {Λ u v r₀ ru rv γ φu φv Θ : ℝ} (hr : 0 < r₀) (hru : ru ≠ 0)
    (hrv : 0 < rv) (hγ : 0 < γ) :
    ∃ a < u, ∃ b < v, ∃ Ω r φ : ℝ × ℝ → ℝ,
      let D := Icc a u ×ˢ Icc b v
      let p := (u, v)
      IsDoubleNullSolution 3 Λ D Ω r φ ∧
      r p = r₀ ∧ partialU D r p = ru ∧ partialV D r p = rv ∧
      Model2.renormLapse D Ω r p = γ ∧
      partialU D φ p = φu ∧ partialV D φ p = φv ∧
      bondiRadial D r (bondiRadial D r φ) p = Θ := by
  let w := Real.log (γ * rv)
  let g := Θ * rv ^ 2
  let B := edge u r₀ ru φu 0 w
  let L := edge v r₀ rv φv g w
  obtain ⟨CB, hCB, HB⟩ := edge_bounded u r₀ ru φu 0 w hru
  obtain ⟨CL, hCL, HL⟩ := edge_bounded v r₀ rv φv g w hrv.ne'
  obtain ⟨h, hh, H⟩ := gt23_uniform_goursat_width Λ (r₀ / 2) 1 (max CB CL)
    (by positivity) zero_le_one (hCB.trans (le_max_left _ _))
  let a := u - min 1 h
  let b := v - min 1 (r₀ / (2 * rv))
  have ha : a < u := sub_lt_self _ (lt_min one_pos hh)
  have hb : b < v := sub_lt_self _ (lt_min one_pos (by positivity))
  have ha₁ : u - 1 ≤ a := sub_le_sub_left (min_le_left _ _) _
  have hb₁ : v - 1 ≤ b := sub_le_sub_left (min_le_left _ _) _
  have hUB := uniqueDiffOn_uIcc_of_ne ha.ne'
  have hVL := uniqueDiffOn_uIcc_of_ne hb.ne'
  have hNorm := gt23_dataNorm_upper
    (fun t ht => ((HB a ha ha₁ t ht).1).trans (le_max_left CB CL))
    (fun t ht => ((HB a ha ha₁ t ht).2).trans (le_max_left CB CL))
    (fun t ht => ((HL b hb hb₁ t ht).1).trans (le_max_right CB CL))
    (fun t ht => ((HL b hb hb₁ t ht).2).trans (le_max_right CB CL))
  have hPos : ∀ t ∈ uIcc v b, r₀ / 2 ≤ (L t).1 := by
    intro t ht
    rw [uIcc_comm, uIcc_of_le hb.le] at ht
    have hlow : v - r₀ / (2 * rv) ≤ t :=
      (sub_le_sub_left (min_le_right _ _) _).trans ht.1
    have hlow' : -(r₀ / 2) ≤ rv * (t - v) := by
      have h := mul_le_mul_of_nonneg_left (show -(r₀ / (2 * rv)) ≤ t - v by linarith) hrv.le
      convert h using 1
      field_simp
    change r₀ / 2 ≤ r₀ + rv * (t - v)
    linarith
  have hCorner : B u = L v := by simp [B, L, edge, edgeLapse]
  have hWidth : |a - u| ≤ h := by
    rw [abs_of_neg (sub_neg.mpr ha)]
    simp [a]
  have hHeight : |b - v| ≤ 1 := by
    rw [abs_of_neg (sub_neg.mpr hb)]
    simp [b]
  obtain ⟨Y, hSol, _, hL, hB⟩ := H 3 (by decide) u a v b B L ha.ne' hb.ne' hCorner hPos
    (edge_contDiff 3 ..).contDiffOn (edge_contDiff 3 ..).contDiffOn
    (edge_contDiff 4 ..).fst.contDiffOn (edge_contDiff 4 ..).fst.contDiffOn
    (fun t ht => (edge_tangential hUB hru ht).2.2.2.2)
    (fun t ht => (edge_tangential hVL hrv.ne' ht).2.2.2.2) hHeight hNorm hWidth
  let D := uIcc u a ×ˢ uIcc v b
  let p := (u, v)
  let Ω := fun q : ℝ × ℝ => Real.exp (Y q).2.1
  let r := fun q : ℝ × ℝ => (Y q).1
  let φ := fun q : ℝ × ℝ => (Y q).2.2
  have hp : p ∈ D := ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hr₀ : r p = r₀ := by simpa [r, p, L, edge] using congrArg Prod.fst (hL v hp.2)
  have hΩ₀ : Ω p = γ * rv := by
    simpa [Ω, p, hL v hp.2, L, edge, edgeLapse, w] using Real.exp_log (mul_pos hγ hrv)
  obtain ⟨hru', hφu'⟩ : partialU D r p = ru ∧ partialU D φ p = φu := by
    have htr := gt10_traceU ha.ne' hb.ne' (hSol.2.2.2.1.of_le (by decide)) hp
    have htf := gt10_traceU ha.ne' hb.ne' (hSol.2.2.2.2.1.of_le (by decide)) hp
    have hR : EqOn (fun t => r (t, v)) (fun t => (B t).1) (uIcc u a) :=
      fun t ht => congrArg Prod.fst (hB t ht)
    have hF : EqOn (fun t => φ (t, v)) (fun t => (B t).2.2) (uIcc u a) :=
      fun t ht => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hB t ht)
    exact ⟨htr.1.symm.trans ((derivWithin_congr hR (hR hp.1)).trans
      (edge_tangential hUB hru hp.1).1), htf.1.symm.trans
      ((derivWithin_congr hF (hF hp.1)).trans (by
        simpa using (edge_tangential (f := φu) (g := 0) (t₀ := u) (r := r₀) (w := w)
          hUB hru hp.1).2.2.1))⟩
  have hR : EqOn (fun t => r (u, t)) (fun t => (L t).1) (uIcc v b) :=
    fun t ht => congrArg Prod.fst (hL t ht)
  have hF : EqOn (fun t => φ (u, t)) (fun t => (L t).2.2) (uIcc v b) :=
    fun t ht => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hL t ht)
  have htr := gt10_traceV ha.ne' hb.ne' (hSol.2.2.2.1.of_le (by decide)) hp
  have htf := gt10_traceV ha.ne' hb.ne' (hSol.2.2.2.2.1.of_le (by decide)) hp
  have hj := edge_tangential (r := r₀) (f := φv) (g := g) (w := w) (t₀ := v) hVL hrv.ne' hp.2
  have hrv' := htr.1.symm.trans ((derivWithin_congr hR (hR hp.2)).trans hj.1)
  have hrvv := htr.2.symm.trans ((iteratedDerivWithin_congr hR hp.2).trans hj.2.1)
  have hφv' : partialV D φ p = φv := htf.1.symm.trans
    ((derivWithin_congr hF (hF hp.2)).trans (by simpa [p, L] using hj.2.2.1))
  have hφvv := htf.2.symm.trans ((iteratedDerivWithin_congr hF hp.2).trans hj.2.2.2.1)
  have hγ' : Model2.renormLapse D Ω r p = γ := by
    rw [Model2.renormLapse, hΩ₀, hrv', mul_div_cancel_right₀ _ hrv.ne']
  have hΘ : bondiRadial D r (bondiRadial D r φ) p = Θ := by
    have hV := contDiffOn_partialV (n := 1) (hSol.2.2.2.2.1.of_le (by decide)) hSol.2.1
    have hR' := contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by decide)) hSol.2.1
    have hdV : DifferentiableWithinAt ℝ (partialV D φ) D p :=
      hV.differentiableOn one_ne_zero p hp
    have hdR : DifferentiableWithinAt ℝ (partialV D r) D p :=
      hR'.differentiableOn one_ne_zero p hp
    rw [bondiRadial, show bondiRadial D r φ = fun z => partialV D φ z / partialV D r z from rfl,
      Cont180.partialV_div' (hSol.2.1 p hp) (by rw [hrv']; exact hrv.ne') hdV hdR, hφvv, hrvv, hrv']
    dsimp only [g]
    field_simp
    ring
  have hD : D = Icc a u ×ˢ Icc b v := by
    dsimp only [D]
    rw [uIcc_comm (a := u), uIcc_of_le ha.le, uIcc_comm (a := v), uIcc_of_le hb.le]
  exact ⟨a, ha, b, hb, Ω, r, φ, hD ▸ ⟨hSol, hr₀, hru', hrv', hγ', hφu', hφv', hΘ⟩⟩

end CriticalCollapse.Cond.O2D2

module

public import CriticalCollapse.Proofs.Mgapp295.H2Hardy

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgh2292 Mgp282 Mixed204 Mgi284

/-- Graph node `MG-H2#h2bc`: the squared version
of the source pointwise second-radial-derivative estimate, with an arbitrary positive Young parameter. -/
theorem mgH2_secondDerivative_sq_young {r g d K x y z f ε : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hg : 1 ≤ g) (hd : 0 ≤ d) (_hK : 0 ≤ K) (hdK : d ≤ K * r)
    (hid : r * g * x = 2 * r * y + z - r * d * f) :
    r * x ^ 2 ≤ (1 + ε) * (6 * r * y ^ 2 + 3 * z ^ 2 / r) +
      (1 + 1 / ε) * K ^ 2 * r ^ 3 * f ^ 2 := by
  have he : g * x = 2 * y + z / r - d * f := by
    apply (mul_left_cancel₀ hr.ne')
    calc r * (g * x) = 2 * r * y + z - r * d * f := by simpa only [mul_assoc] using hid
      _ = r * (2 * y + z / r - d * f) := by field_simp
  have hx : x ^ 2 ≤ (g * x) ^ 2 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ g ^ 2 - 1) (sq_nonneg x)]
  have hab : (2 * y + z / r) ^ 2 ≤ 6 * y ^ 2 + 3 * (z / r) ^ 2 := by
    nlinarith [sq_nonneg (y - z / r)]
  have hYoung : (2 * y + z / r - d * f) ^ 2 ≤
      (1 + ε) * (2 * y + z / r) ^ 2 + (1 + 1 / ε) * (d * f) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hε).mp
    have hid : ε * ((1 + ε) * (2 * y + z / r) ^ 2 + (1 + 1 / ε) * (d * f) ^ 2 - (2 * y + z / r - d * f) ^ 2) =
        (ε * (2 * y + z / r) + d * f) ^ 2 := by field_simp; ring
    nlinarith only [sq_nonneg (ε * (2 * y + z / r) + d * f),hid]
  have hd2 : d ^ 2 ≤ (K * r) ^ 2 := by nlinarith
  have hdf : (d * f) ^ 2 ≤ (K * r) ^ 2 * f ^ 2 := by
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hd2 (sq_nonneg f)
  have hab' := mul_le_mul_of_nonneg_left hab (show 0 ≤ 1 + ε by positivity)
  have hdf' := mul_le_mul_of_nonneg_left hdf (show 0 ≤ 1 + 1 / ε by positivity)
  calc
    r * x ^ 2 ≤ r * (g * x) ^ 2 := mul_le_mul_of_nonneg_left hx hr.le
    _ = r * (2 * y + z / r - d * f) ^ 2 := by rw [he]
    _ ≤ r * ((1 + ε) * (6 * y ^ 2 + 3 * (z / r) ^ 2) + (1 + 1 / ε) * (K * r) ^ 2 * f ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hYoung,hab',hdf']) hr.le
    _ = _ := by field_simp

/-- Graph node `MG-H2#h2bc`: the parameterized squared source
estimate for ∂r²φ at every positive-radius Bondi point, proved from B1-ξ and
MG-GEOM. Every differentiated field uses its within-Bondi-domain derivative. -/
theorem mgH2_secondDerivative_pointwise_young {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ ε : ℝ} (hε : 0 < ε)
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hr : 0 < q.2) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    q.2 * partialV U X q ^ 2 ≤
      (1 + ε) * (6 * q.2 * partialV U w q ^ 2 + 3 * (w q - gb q * X q) ^ 2 / q.2) +
      (1 + 1 / ε) * (2 * |Λ| / δ) ^ 2 * q.2 ^ 3 * X q ^ 2 := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  have hjet := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hgeom := fullBondi_gb_C2 hΛ hd ha hDp hv
  have hUD := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv q hq
  have dX := hjet.2.differentiableOn (by norm_num) q hq
  have dw := hjet.1.differentiableOn (by norm_num) q hq
  have dg := hgeom.differentiableOn (by norm_num) q hq
  have hid := (clause_Bxi hΛ hd ha hDp hv q hq).1
  change partialV U (fun p => p.2 * (w p - gb p * X p)) q = -q.2 * partialV U w q at hid
  change partialV U (fun p : ℝ × ℝ => p.2 * (w - gb * X) p) q = -q.2 * partialV U w q at hid
  rw [DoubleNull.partialV_mul hUD differentiableWithinAt_snd (dw.sub (dg.mul dX)),
    radial_partialV hUD] at hid
  have hsub : partialV U (w - gb * X) q = partialV U w q - partialV U (gb * X) q :=
    DoubleNull.partialV_sub hUD dw (dg.mul dX)
  have hmul : partialV U (gb * X) q = partialV U gb q * X q + gb q * partialV U X q :=
    DoubleNull.partialV_mul hUD dg dX
  rw [hsub,hmul] at hid
  simp only [Pi.sub_apply, Pi.mul_apply] at hid
  have hgeo : 1 ≤ gb q ∧ 0 ≤ partialV U gb q ∧
      partialV U gb q ≤ (2 * |Λ| / (1 - Elem.dataMass Λ R φd ρ₀)) * q.2 := by
    obtain ⟨p,hp,he⟩ := hq
    have hh := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv p hp ((mem_deltaP_iff.mp hp).2.2.1.trans ha2)
    rw [he] at hh
    refine ⟨hh.2.1.1, hh.2.2.2.1.1, ?_⟩
    have hle := hh.2.2.2.1.2.2
    rw [← hh.2.2.2.1.2.1] at hle
    convert hle using 1
    ring
  have hδ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  apply mgH2_secondDerivative_sq_young hε hr hgeo.1 hgeo.2.1 (by positivity) hgeo.2.2
  linarith only [hid]

end CriticalCollapse.Mgapp295

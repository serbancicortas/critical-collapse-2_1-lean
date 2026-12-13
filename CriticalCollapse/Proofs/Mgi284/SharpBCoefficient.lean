module

public import CriticalCollapse.Proofs.Mgi284.SharpBIdentity
public import CriticalCollapse.Proofs.Mgi284.SharpCoefficient

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSI-SOURCE#sharp`, H4MG-CLOSE L178–183: B and its
first radial derivative have the weighted bounds with c₄=|Λ|c₁E/2 derived
from the supplied H1/H2 constants, on every positive-radius point of a full slice. -/
theorem mgPsiSource_B_coefficients_of_slice_inputs
    {k : ℕ} {Λ R A At E : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ha2 : a ≤ 2 * ρ₀) (ht : t ∈ Ico 0 a)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E)
    (hpt : ∀ y ∈ Ioc 0 (r (t,a)),
      |bondiX D r φ a (uB D r t,y)| ≤ (A + At) * y ^ (-1 + (1 / 100 : ℝ) / 2))
    (henergy : (∫ y in (0 : ℝ)..r (t,a),
      y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ E ^ 2) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    let c4 := |Λ| * c1 * E / 2
    ∀ b ∈ Ioc 0 (r (t,a)),
      |sourceB U gb (uB D r t,b)| ≤ c4 * b ^ (3 + ρ / 2) ∧
      |partialV U (sourceB U gb) (uB D r t,b)| ≤ 3 * c4 * b ^ (2 + ρ / 2) := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  let c4 := |Λ| * c1 * E / 2
  have ha : 0 < a := ht.1.trans_lt ht.2
  have hc := mgPsiSource_sharp_coefficients_of_slice_inputs hΛ hd hρ₀ hm hDp hv ha2 ht hA hAt hE hpt henergy
  intro b hb
  obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hb.1.le,hb.2⟩
  have hq : (uB D r t,b) ∈ U := ⟨(t,v),hp,he⟩
  have hpow1 : b * b ^ (2 + ρ / 2) = b ^ (3 + ρ / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb.1]
    congr 1; ring
  have hpow2 : b ^ 2 * b ^ (ρ / 2) = b ^ (2 + ρ / 2) := by
    rw [← Real.rpow_natCast b 2,← Real.rpow_add hb.1]; norm_num
  constructor
  · dsimp only [sourceB]
    rw [abs_mul,abs_of_pos hb.1]
    calc
      _ ≤ b * (|Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E) :=
        mul_le_mul_of_nonneg_left (hc b hb).2.2 hb.1.le
      _ = c4 * (b * b ^ (2 + ρ / 2)) := by dsimp only [c4]; ring
      _ = _ := by rw [hpow1]
  · rw [(mgPsiSource_B_radial_identities hΛ hd ha hDp hv _ hq).1]
    calc
      _ ≤ |partialU U gb (uB D r t,b)| + |(|Λ| * b ^ 2 * partialU U gam (uB D r t,b))| := abs_add_le _ _
      _ = |partialU U gb (uB D r t,b)| + |Λ| * b ^ 2 * |partialU U gam (uB D r t,b)| := by
        rw [abs_mul,abs_mul,abs_abs,abs_pow,sq_abs]
      _ ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E + |Λ| * b ^ 2 * (c1 * b ^ (ρ / 2) * E) :=
        add_le_add (hc b hb).2.2 (mul_le_mul_of_nonneg_left (hc b hb).1 (by positivity))
      _ = c4 * b ^ (2 + ρ / 2) + 2 * c4 * (b ^ 2 * b ^ (ρ / 2)) := by dsimp only [c4]; ring
      _ = _ := by rw [hpow2]; ring

end CriticalCollapse.Mgi284

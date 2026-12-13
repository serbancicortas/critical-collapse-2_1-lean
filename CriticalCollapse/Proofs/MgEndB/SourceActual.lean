module

public import CriticalCollapse.Proofs.MgEndB.SourceSum
public import CriticalCollapse.Proofs.MgEndB.SourceJetsFull

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- Graph node MG-PSI-SOURCE#sharp, H4MG-CLOSE L174–202: the actual
source has the exact eight-term pointwise majorant on each full radial
slice, from precisely the supplied H1 and H2 bounds. All coefficient and
third-jet identities are derived internally; no radius smallness is used. -/
theorem psi_source_pointwise {k : ℕ} {Λ R a ρ₀ t A At E : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (ht : t ∈ Ico 0 a)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E)
    (hpt1 : ∀ y ∈ Ioc 0 (r (t,a)), |y*bondiX D r φ a (uB D r t,y)| ≤ A)
    (hptw : ∀ y ∈ Ioc 0 (r (t,a)),
      |bondiX D r φ a (uB D r t,y)| ≤ (A+At)*y^(-1+(1/100:ℝ)/2))
    (henergy : (∫ y in (0:ℝ)..r (t,a),
      y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2) :
    let ρ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c1 := 4*(A+At)/(δ*Real.sqrt ρ)
    let c4 := |Λ| *c1*E/2
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let ps := psi U w
    ∀ b ∈ Ioc 0 (r (t,a)),
      let q := (uB D r t,b)
      b^(1-ρ)*sourceG U gb X q^2 ≤
        24*(3+A^2)^2*(A+At)^2*c4^2*b^(2+ρ) +
        96*|Λ|^2*(A+At)^4/δ^2*b^(4+ρ)*partialV U w q^2 +
        108*c4^2*b^6*partialV U X q^2 + 60*c4^2*b^4*(w q-gb q*X q)^2 +
        60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*b^6 +
        240*|Λ|^2/δ^2*c4^2*b^10*partialV U X q^2 +
        60*c4^2*b^5*partialV U ps q^2 + 240*c4^2*b^3*ps q^2 := by
  intro ρ δ c1 c4 U X w gb ps b hb q
  have ha : 0 < a := ht.1.trans_lt ht.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hc1 : 0 ≤ c1 := by dsimp only [c1,ρ]; positivity
  have hc4 : 0 ≤ c4 := by dsimp only [c4]; positivity
  obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hb.1.le,hb.2⟩
  have hq : q ∈ U := ⟨(t,v),hp,he⟩
  have hqoff : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
    refine ⟨(t,v),⟨hp,?_⟩,he⟩
    intro hz
    have hr0 := (hd.2.2.2.2.2.2.1 _ (hDp hp)).2.mpr hz
    have hb0 : b = 0 := by simpa only [chartMap,hr0] using (congrArg Prod.snd he).symm
    exact hb.1.ne' hb0
  have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
  rw [he] at hg
  have hX := hpt1 b hb
  have hXw := hptw b hb
  have hX2 : b^2*X q^2 ≤ A^2 := by
    simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hX 2
  have hgr : |partialV U gb q| ≤ 2*|Λ| *b/δ := by
    rw [abs_of_nonneg hg.2.2.2.1.1,hg.2.2.2.1.2.1]
    exact hg.2.2.2.1.2.2
  have hgrr : |partialV U (partialV U gb) q| ≤ 2*|Λ| *(1+A^2)/δ := by
    rw [abs_of_nonneg hg.2.2.2.2.1,hg.2.2.2.2.2]
    calc
      _ ≤ |Λ| *(2/δ)*(1+A^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg.2.2.1.2 (abs_nonneg Λ))
          (by linarith only [hX2]) (by positivity) (by positivity)
      _ = _ := by ring
  have hc := Mgi284.mgPsiSource_sharp_coefficients_of_slice_inputs hΛ hd hρ₀ hm hDp hv ha2 ht hA hAt hE hptw henergy
  have hB := Mgi284.mgPsiSource_B_coefficients_of_slice_inputs hΛ hd hρ₀ hm hDp hv ha2 ht hA hAt hE hptw henergy
  have hj := source_full_radial_identities hΛ hd hf ha hDp hv q hqoff
  have hBrr := (Mgi284.mgPsiSource_B_radial_identities hΛ hd ha hDp hv q hq).2
  have h1 : |partialV U (partialV U (sourceB U gb)) q * X q| ≤
      2*(3+A^2)*(A+At)*c4*b^ρ + (4*|Λ|/δ)*(A+At)^2*b^(1+ρ)*|partialV U w q| := by
    rw [hBrr]
    have hh := Mgi284.mgPsiSource_T1_scalar (wr := partialV U w q) hb.1 hδ hA (add_nonneg hA hAt)
      (abs_nonneg Λ) (mul_nonneg hc1 hE) (by linarith only [hg.2.2.1.1]) hg.2.2.1.2
      hX hXw (show |partialU U (bondiGam D Ω r a) q| ≤ (c1*E)*b^(ρ/2) by
        convert (hc b hb).1 using 1 <;> ring)
    convert hh using 1 <;> dsimp only [c4] <;> ring
  have h2 : |2*partialV U (sourceB U gb) q*partialV U X q| ≤
      6*c4*b^(2+ρ/2)*|partialV U X q| := by
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    calc
      _ ≤ 2*(3*c4*b^(2+ρ/2))*|partialV U X q| := by gcongr; exact (hB b hb).2
      _ = _ := by ring
  have h3 := source_T3_square hb.1 hc4 hg.2.1.1 hX (hB b hb).1 hgr hgrr hj.2
  exact source_G_square hb.1 hj.1 h1 h2 h3

end CriticalCollapse.MgEndB

module

public import CriticalCollapse.Proofs.MiscBGA.QuotientJoint

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic transport step for Graph node GT-CONT-N52. The top commuted field need not have a V derivative: its
transport equation, zero terminal data, and a jointly differentiable
vanishing residual give a jointly continuous quotient by V. All derivatives
on the closed rectangle are within derivatives. This lemma does not assert
that the actual residual has already been extracted from the node inputs. -/
theorem gtContN52_topTransportQuotient
    {r rU g gU F FV : ℝ × ℝ → ℝ} {a b V0 : ℝ}
    (hab : a < b) (hV0 : 0 < V0)
    (hr : ContinuousOn r (Icc a b ×ˢ Icc 0 V0))
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < r p)
    (hFV : ContinuousOn FV (Icc a b ×ˢ Icc 0 V0))
    (hF0 : ∀ u ∈ Icc a b, F (u,0)=0)
    (hFd : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => F (u,W)) (FV (u,V)) (Icc 0 V0) V)
    (hru : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun s => r (s,V)) (rU (u,V)) (Icc a b) u)
    (hgu : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun s => g (s,V)) (gU (u,V)) (Icc a b) u)
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 V0,
      2*gU p+rU p/r p*g p=F p)
    (hgb : ∀ V ∈ Icc 0 V0, g (b,V)=0) :
    ∃ q : ℝ × ℝ → ℝ, Continuous q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, g p=p.2*q p) := by
  obtain ⟨qF,hqF,hqFeq,_⟩ := gtContN52_jointQuotient hab.le hV0 hFV hF0 hFd
  have hFrel : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, F p=p.2*qF p := by
    intro p hp
    by_cases hz : p.2=0
    · have he : F p=0 := by simpa only [← hz] using hF0 p.1 hp.1
      rw [he,hz,zero_mul]
    · rw [hqFeq p hp (lt_of_le_of_ne hp.2.1 (Ne.symm hz))]
      field_simp
  let clip := fun p : ℝ × ℝ => (min b (max a p.1),min V0 (max 0 p.2))
  have hclip : ∀ p, clip p ∈ Icc a b ×ˢ Icc 0 V0 := by
    intro p
    exact ⟨⟨le_min hab.le (le_max_left _ _),min_le_left _ _⟩,
      ⟨le_min hV0.le (le_max_left _ _),min_le_left _ _⟩⟩
  have hfix : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, clip p=p := by
    intro p hp
    apply Prod.ext
    · dsimp only [clip]
      rw [max_eq_right hp.1.1,min_eq_right hp.1.2]
    · dsimp only [clip]
      rw [max_eq_right hp.2.1,min_eq_right hp.2.2]
  let R := r ∘ clip
  have hR : Continuous R := hr.comp_continuous (by dsimp [clip]; fun_prop) hclip
  have hRp : ∀ p, 0 < R p := fun p => hrpos _ (hclip p)
  have hReq : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, R p=r p := by
    intro p hp
    change r (clip p)=r p
    rw [hfix p hp]
  let A := fun p : ℝ × ℝ => ∫ s in b..p.1, Real.sqrt (R (s,p.2))*qF (s,p.2)/2
  have hA : Continuous A := by
    have h := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := b)
      (f := fun V : ℝ => fun s : ℝ => Real.sqrt (R (s,V))*qF (s,V)/2)
      (by fun_prop)
    exact h.comp (continuous_snd.prodMk continuous_fst)
  let q := fun p => A p/Real.sqrt (R p)
  have hq : Continuous q := hA.div hR.sqrt (fun p => (Real.sqrt_pos.mpr (hRp p)).ne')
  refine ⟨q,hq,?_⟩
  intro p hp
  have hsub : Icc p.1 b ⊆ Icc a b := Icc_subset_Icc hp.1.1 le_rfl
  have hFrow : ContinuousOn (fun s => F (s,p.2)) (Icc p.1 b) := by
    have he : EqOn (fun s => F (s,p.2)) (fun s => p.2*qF (s,p.2)) (Icc p.1 b) := by
      intro s hs
      dsimp only
      exact hFrel (s,p.2) ⟨hsub hs,hp.2⟩
    exact (by fun_prop : Continuous (fun s => p.2*qF (s,p.2))).continuousOn.congr he
  have hprod : ∀ s ∈ Icc p.1 b,
      HasDerivWithinAt (fun t => Real.sqrt (r (t,p.2))*g (t,p.2))
        (Real.sqrt (r (s,p.2))*F (s,p.2)/2) (Icc a b) s := by
    intro s hs
    have hrsp := hrpos (s,p.2) ⟨hsub hs,hp.2⟩
    have hsqrt : 0 < Real.sqrt (r (s,p.2)) := Real.sqrt_pos.mpr hrsp
    have hd := ((hru s (hsub hs) p.2 hp.2).sqrt hrsp.ne').mul (hgu s (hsub hs) p.2 hp.2)
    convert hd using 1
    have he := heq (s,p.2) ⟨hsub hs,hp.2⟩
    have hsq := Real.sq_sqrt hrsp.le
    field_simp [hrsp.ne'] at he
    field_simp [hsqrt.ne']
    rw [hsq]
    nlinarith [he]
  have hcont : ContinuousOn (fun s => Real.sqrt (r (s,p.2))*g (s,p.2)) (Icc p.1 b) :=
    fun s hs => ((hprod s hs).mono hsub).continuousWithinAt
  have hrrow : ContinuousOn (fun s => r (s,p.2)) (Icc p.1 b) :=
    hr.comp (by fun_prop : ContinuousOn (fun s : ℝ => (s,p.2)) (Icc p.1 b))
      (fun s hs => ⟨hsub hs,hp.2⟩)
  have hint : IntervalIntegrable (fun s => Real.sqrt (r (s,p.2))*F (s,p.2)/2) volume p.1 b :=
    ((hrrow.sqrt.mul hFrow).div_const 2).intervalIntegrable_of_Icc hp.1.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1.2 hcont
    (fun s hs => (hprod s ⟨hs.1.le,hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds (hp.1.1.trans_lt hs.1) hs.2)) hint
  rw [hgb p.2 hp.2,mul_zero,zero_sub] at hftc
  have hscale : (∫ s in p.1..b, Real.sqrt (r (s,p.2))*F (s,p.2)/2) = -p.2*A p := by
    rw [show -p.2*A p=p.2*(-A p) by ring]
    dsimp only [A]
    rw [← intervalIntegral.integral_symm,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hp.1.2] at hs
    dsimp only
    rw [hReq (s,p.2) ⟨hsub hs,hp.2⟩,hFrel (s,p.2) ⟨hsub hs,hp.2⟩]
    ring
  have hrp := Real.sqrt_pos.mpr (hrpos p hp)
  dsimp only [q]
  rw [hReq p hp]
  rw [hscale] at hftc
  rw [← mul_div_assoc]
  apply (eq_div_iff hrp.ne').mpr
  nlinarith [hftc]

end CriticalCollapse.MiscBGA

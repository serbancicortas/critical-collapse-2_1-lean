module

public import CriticalCollapse.Proofs.BnChainA.MarchingStrip
public import CriticalCollapse.Proofs.Bnc293.MarchingGeometry
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set GtCore148 YClass
open scoped Pointwise

/-- Graph node BNC09-Rp-LOC#marching, actual initial cone bounds
: the step-1 scalar profiles, shifted to
the original null coordinate, supply every GT-10 long-edge input.
The literal C3/C4 sum gives both vector norms; the slope lower bound
integrates to the radius margin and Ray is transported within domains. -/
theorem bnc09RpLoc_march_cone {c H ρ K : ℝ} (hρ : 0 < ρ) (hρH : ρ < H)
    {r ω φ : ℝ → ℝ}
    (cr : ContDiffOn ℝ 4 r (Icc 0 H)) (cw : ContDiffOn ℝ 3 ω (Icc 0 H))
    (cp : ContDiffOn ℝ 3 φ (Icc 0 H)) (hr0 : r 0=0)
    (hn : ckNorm 3 H φ+ckNorm 3 H ω+ckNorm 4 H r ≤ K)
    (hslope : ∀ y ∈ Icc 0 H, 1/4 ≤ derivWithin r (Icc 0 H) y)
    (hray : ∀ y ∈ Icc 0 H, derivWithin ω (Icc 0 H) y*derivWithin r (Icc 0 H) y =
      derivWithin (derivWithin r (Icc 0 H)) (Icc 0 H) y+
        r y*(derivWithin φ (Icc 0 H) y*derivWithin φ (Icc 0 H) y)) :
    let XL := fun v => (r (v-c),ω (v-c),φ (v-c))
    ContDiffOn ℝ 3 XL (Icc c (c+H)) ∧
    ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc c (c+H)) ∧
    (∀ v ∈ Icc c (c+H), (v-c)/4 ≤ (XL v).1) ∧
    (∀ v ∈ Icc c (c+H), edgeRay (Icc c (c+H)) XL v=0) ∧
    (∀ v ∈ Icc (c+ρ/2) (c+H), ‖XL v‖ ≤ K ∧
      ‖derivWithin XL (Icc (c+ρ/2) (c+H)) v‖ ≤ K) := by
  intro XL
  have hH : 0 < H := hρ.trans hρH
  have nr := ckNorm_nonneg (k := 4) (ℓ := H) (f := r)
  have nw := ckNorm_nonneg (k := 3) (ℓ := H) (f := ω)
  have np := ckNorm_nonneg (k := 3) (ℓ := H) (f := φ)
  have maps : MapsTo (fun v => v-c) (Icc c (c+H)) (Icc 0 H) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have translate : -c +ᵥ Icc c (c+H)=Icc (0:ℝ) H := by
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem,neg_neg,vadd_eq_add,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : ℝ → E) (v : ℝ) :
      derivWithin (fun t => f (t-c)) (Icc c (c+H)) v=derivWithin f (Icc 0 H) (v-c) := by
    rw [derivWithin_comp_sub_const,translate]
  have second (v : ℝ) : iteratedDerivWithin 2 (fun t => r (t-c)) (Icc c (c+H)) v=
      iteratedDerivWithin 2 r (Icc 0 H) (v-c) := by
    rw [iteratedDerivWithin_comp_sub_const,translate]
  have cx : ContDiffOn ℝ 3 XL (Icc c (c+H)) :=
    ((cr.of_le (by norm_num)).prodMk (cw.prodMk cp)).comp (by fun_prop) maps
  refine ⟨cx,cr.comp (by fun_prop) maps,?_,?_,?_⟩
  · intro v hv
    exact Bnc293.bnc09RpLoc_cone_radius_lower hH (cr.of_le (by norm_num)) hr0 hslope _ (maps hv)
  · intro v hv
    have hh := hray (v-c) (maps hv)
    dsimp only [edgeRay,XL]
    rw [second,shifted ω,shifted r,shifted φ]
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    nlinarith only [hh]
  · intro v hv
    have hvfull : v ∈ Icc c (c+H) := ⟨by linarith [hv.1],hv.2⟩
    have hy := maps hvfull
    have val {k : ℕ} {f : ℝ → ℝ} (cf : ContDiffOn ℝ k f (Icc 0 H)) :
        |f (v-c)| ≤ ckNorm k H f := abs_le_ckNorm cf (Nat.zero_le _) hy
    have der {k : ℕ} {f : ℝ → ℝ} (cf : ContDiffOn ℝ k f (Icc 0 H)) (hk : 1 ≤ k) :
        |derivWithin f (Icc 0 H) (v-c)| ≤ ckNorm k H f := by
      simpa only [iteratedDerivWithin_one] using abs_le_ckNorm cf hk hy
    have bound (a b d : ℝ) (ha : |a| ≤ ckNorm 4 H r)
        (hb : |b| ≤ ckNorm 3 H ω) (hd : |d| ≤ ckNorm 3 H φ) : ‖(a,b,d)‖ ≤ K := by
      simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
      exact ⟨by linarith,by linarith,by linarith⟩
    refine ⟨bound _ _ _ (val cr) (val cw) (val cp),?_⟩
    have sub : Icc (c+ρ/2) (c+H) ⊆ Icc c (c+H) := by
      intro t ht
      exact ⟨by linarith [ht.1],ht.2⟩
    rw [derivWithin_subset sub (uniqueDiffOn_Icc (by linarith) v hv)
      (cx.differentiableOn (by norm_num) v hvfull)]
    have he := shifted (fun y => (r y,ω y,φ y)) v
    rw [he]
    have hd := ((cr.differentiableOn (by norm_num) _ hy).hasDerivWithinAt.prodMk
      ((cw.differentiableOn (by norm_num) _ hy).hasDerivWithinAt.prodMk
        (cp.differentiableOn (by norm_num) _ hy).hasDerivWithinAt)).derivWithin
          (uniqueDiffOn_Icc hH _ hy)
    rw [hd]
    exact bound _ _ _ (der cr (by norm_num)) (der cw (by norm_num)) (der cp (by norm_num))

end CriticalCollapse.BnChainA

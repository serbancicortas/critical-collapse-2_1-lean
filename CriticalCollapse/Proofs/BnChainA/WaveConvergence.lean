module

public import CriticalCollapse.Proofs.BnChainA.IntegralLimit
public import CriticalCollapse.Proofs.BnChainA.EdgeDataLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 Bnc04b
open scoped Pointwise

/-- Graph node BNC09-Rp-LOC#limit-c3, complete wave jet convergence
: lower compactness, the actual wave equations,
convergent forcing and prescribed edge jets give convergence at the
next order throughout the closed rectangle. No top solution jet is an input. -/
theorem bnc09RpLoc_wave_jet_limit {a b d e : ℝ}
    (hab : a ≠ b) (hde : d ≠ e) {k : ℕ} (hk : 1 ≤ k)
    {fn Hn : ℕ → ℝ × ℝ → ℝ} {f H : ℝ × ℝ → ℝ} {Eu Ev : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ (k+1 : ℕ) (fn n) (uIcc a b ×ˢ uIcc d e))
    (hHn : ∀ n, ContDiffOn ℝ k (Hn n) (uIcc a b ×ˢ uIcc d e))
    (hH : ContDiffOn ℝ k H (uIcc a b ×ˢ uIcc d e))
    (heq : ∀ n, EqOn (partialU (uIcc a b ×ˢ uIcc d e)
      (partialV (uIcc a b ×ˢ uIcc d e) (fn n))) (Hn n) (uIcc a b ×ˢ uIcc d e))
    (lf : UniformJetLimit k (uIcc a b ×ˢ uIcc d e) fn f)
    (lh : UniformJetLimit k (uIcc a b ×ˢ uIcc d e) Hn H)
    (lu : TendstoUniformlyOn (fun n => iteratedDerivWithin (k+1)
      (fun u => fn n (u,d)) (uIcc a b)) Eu atTop (uIcc a b))
    (lv : TendstoUniformlyOn (fun n => iteratedDerivWithin (k+1)
      (fun v => fn n (a,v)) (uIcc d e)) Ev atTop (uIcc d e)) :
    ContDiffOn ℝ (k+1 : ℕ) f (uIcc a b ×ˢ uIcc d e) ∧
    UniformJetLimit (k+1) (uIcc a b ×ˢ uIcc d e) fn f := by
  let Q := uIcc a b ×ˢ uIcc d e
  have hc : Convex ℝ Q := (convex_uIcc _ _).prod (convex_uIcc _ _)
  have hint := GGGou2.rectangle_interior_nonempty hab hde
  have hu : UniqueDiffOn ℝ Q := uniqueDiffOn_convex hc hint
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := bnc09RpLoc_wave_pure_limits hab hde hfn
    (fun n => (hfn n).of_le (by exact_mod_cast (show 2 ≤ k+1 by omega))) hHn hH heq lh lu lv
  exact bnc09RpLoc_wave_top_upgrade hc hu hcl hk hfn heq lf
    (uniformJetLimit_mono (Nat.sub_le k 1) lh) hU.uniformCauchySeqOn hV.uniformCauchySeqOn

/-- Graph node BNC09-Rp-LOC#limit-c3, outgoing profile translation
: the prescribed Ck norm on [0,eta] supplies
the actual unshifted edge derivatives required by metric transport. -/
theorem bnc09RpLoc_shifted_trace_jet_limit {c η : ℝ} (hη : 0 < η) (k : ℕ)
    {fn : ℕ → ℝ × ℝ → ℝ} {fC : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (bncQuadrant c η))
    (hfC : ContDiffOn ℝ k fC (Icc 0 η))
    (hl : Tendsto (fun n => YClass.ckNorm k η
      ((fun y => fn n (c,c+y))-fC)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin k (fun v => fn n (c,v)) (Icc c (c+η)))
      (fun v => iteratedDerivWithin k fC (Icc 0 η) (v-c)) atTop (Icc c (c+η)) := by
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 η) (bncQuadrant c η) := by
    intro y hy
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
  have htr (n : ℕ) : ContDiffOn ℝ k (fun y => fn n (c,c+y)) (Icc 0 η) :=
    (hfn n).comp (by fun_prop) hm
  have hj := bnc09RpLoc_ckNorm_jet_limit hη (le_refl k) htr hfC hl
  have hs : c +ᵥ Icc (0:ℝ) η = Icc c (c+η) := by
    ext x
    change x ∈ (fun y : ℝ => c+y) '' Icc 0 η ↔ x ∈ Icc c (c+η)
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · intro hx
      exact ⟨x-c,⟨by linarith [hx.1],by linarith [hx.2]⟩,by simp⟩
  have hmap : MapsTo (fun v : ℝ => v-c) (Icc c (c+η)) (Icc 0 η) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hh := (hj.comp (fun v : ℝ => v-c)).mono hmap
  apply hh.congr (Eventually.of_forall (fun n v hv => ?_))
  have he := congrFun (iteratedDerivWithin_comp_const_add
    (n := k) (f := fun v => fn n (c,v)) (s := Icc 0 η) c) (v-c)
  have hv' : c+(v-c)=v := by ring
  simpa only [hs,hv',Function.comp_apply] using he

/-- Graph node BNC09-Rp-LOC#limit-c3, fixed bottom data
: equality of the actual bottom
traces makes their pure edge jets stationary, at every available order. -/
theorem bnc09RpLoc_fixed_bottom_jets {I : Set ℝ} {c : ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} (k : ℕ)
    (he : ∀ n u, u ∈ I → fn n (u,c)=fn 0 (u,c)) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin k (fun u => fn n (u,c)) I)
      (iteratedDerivWithin k (fun u => fn 0 (u,c)) I) atTop I := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  exact Eventually.of_forall (fun n u hu => by
    rw [iteratedDerivWithin_congr (he n) hu]
    simpa using hδ)

end CriticalCollapse.BnChainA

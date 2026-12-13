module

public import CriticalCollapse.Proofs.BnChainA.GeneralCorner
public import CriticalCollapse.Proofs.BnChainA.MaximalSourceContinuation

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom Gcc258 LocRi191 GtCore148 Bnc181
open scoped ContDiff Pointwise

private theorem cone_jets_subset {k j : ℕ} {f : ℝ → ℝ} {s t : Set ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hf : ContDiffOn ℝ k f t) (hj : j ≤ k) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin j f s x = iteratedDerivWithin j f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht (hf.of_le (by exact_mod_cast hj)) hx]

/-- Graph node BND-O1, source DM construction. Original closed-cone data and their
vertex jets construct the corner solution and the full mixed-data object.
All restriction and translation identities are derived on the original
intervals, including endpoints. No corner solution or MixedData witness
is supplied. This analytic application leaves the actual cone/chart
identifications and regional lapse estimates to their source suppliers. -/
theorem bndO1_mixed_data_from_cone {Λ uIn uS X₂ : ℝ}
    (hΛ : Λ < 0) (hu : uIn < uS) (hX : uS < X₂)
    {a rc wc fc : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Icc uIn uS))
    (cr : ContDiffOn ℝ 4 rc (Icc uS X₂))
    (cw : ContDiffOn ℝ 3 wc (Icc uS X₂))
    (cf : ContDiffOn ℝ 3 fc (Icc uS X₂))
    (hw0 : wc uS = 0) (hr0 : rc uS = 0)
    (hr1 : derivWithin rc (Icc uS X₂) uS = 1/2)
    (hr2 : iteratedDerivWithin 2 rc (Icc uS X₂) uS = 0)
    (hr3 : iteratedDerivWithin 3 rc (Icc uS X₂) uS = |Λ|/4)
    (hr4 : iteratedDerivWithin 4 rc (Icc uS X₂) uS = 0)
    (hf0 : fc uS = a uS)
    (hf1 : derivWithin fc (Icc uS X₂) uS =
      derivWithin a (Icc uIn uS) uS/2)
    (hf2 : iteratedDerivWithin 2 fc (Icc uS X₂) uS =
      (3/8:ℝ)*iteratedDerivWithin 2 a (Icc uIn uS) uS)
    (hf3 : iteratedDerivWithin 3 fc (Icc uS X₂) uS =
      (5/16:ℝ)*iteratedDerivWithin 3 a (Icc uIn uS) uS)
    (ray : ∀ t ∈ Icc uS X₂, derivWithin wc (Icc uS X₂) t*
      derivWithin rc (Icc uS X₂) t =
      derivWithin (derivWithin rc (Icc uS X₂)) (Icc uS X₂) t+
        rc t*(derivWithin fc (Icc uS X₂) t*derivWithin fc (Icc uS X₂) t))
    (hder : ∀ t ∈ Icc uS X₂, 0 < derivWithin rc (Icc uS X₂) t) :
    ∃ η > 0, ∃ Ω r φ : ℝ × ℝ → ℝ,
      MixedData 3 Λ uIn uS X₂ η a (fun t => (rc t,wc t,fc t)) Ω r φ ∧
      (∀ t ∈ Icc uS X₂, 0 < derivWithin rc (Icc uS X₂) t) := by
  let L := min (uS-uIn) (X₂-uS)/2
  have hL : 0 < L := by dsimp only [L]; positivity
  have hleft : uIn ≤ uS-L := by
    have hh := min_le_left (uS-uIn) (X₂-uS)
    dsimp only [L]
    linarith
  have hright : uS+L ≤ X₂ := by
    have hh := min_le_right (uS-uIn) (X₂-uS)
    dsimp only [L]
    linarith
  have sub : Icc uS (uS+L) ⊆ Icc uS X₂ := Icc_subset_Icc le_rfl hright
  have subA : Icc (uS-L) uS ⊆ Icc uIn uS := Icc_subset_Icc hleft le_rfl
  have maps : MapsTo (fun y => uS+y) (Icc 0 L) (Icc uS X₂) := by
    intro y hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have translate : uS +ᵥ Icc (0:ℝ) L = Icc uS (uS+L) := by
    ext t
    simp only [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have jets {k j : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc uS X₂))
      (hj : j ≤ k) {y : ℝ} (hy : y ∈ Icc 0 L) :
      iteratedDerivWithin j (fun z => f (uS+z)) (Icc 0 L) y =
        iteratedDerivWithin j f (Icc uS X₂) (uS+y) := by
    rw [iteratedDerivWithin_comp_const_add,translate]
    apply cone_jets_subset sub (uniqueDiffOn_Icc (by linarith))
      (uniqueDiffOn_Icc hX) hf hj
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have ajets (j : ℕ) :
      iteratedDerivWithin j a (Icc (uS-L) uS) uS =
        iteratedDerivWithin j a (Icc uIn uS) uS := by
    exact cone_jets_subset subA (uniqueDiffOn_Icc (by linarith))
      (uniqueDiffOn_Icc hu) (ha.of_le (by simp))
      le_rfl ⟨by linarith,le_rfl⟩
  have hz : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL.le⟩
  have rjets (j : ℕ) (hj : j ≤ 4) :
      iteratedDerivWithin j (fun z => rc (uS+z)) (Icc 0 L) 0 =
        iteratedDerivWithin j rc (Icc uS X₂) uS := by
    simpa only [add_zero] using jets cr hj hz
  have fjets (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j (fun z => fc (uS+z)) (Icc 0 L) 0 =
        iteratedDerivWithin j fc (Icc uS X₂) uS := by
    simpa only [add_zero] using jets cf hj hz
  have r1 : derivWithin (fun z => rc (uS+z)) (Icc 0 L) 0=1/2 := by
    simpa only [iteratedDerivWithin_one,add_zero] using (rjets 1 (by norm_num)).trans
      (by simpa only [iteratedDerivWithin_one,add_zero] using hr1)
  have f1 : derivWithin (fun z => fc (uS+z)) (Icc 0 L) 0=
      derivWithin a (Icc (uS-L) uS) uS/2 := by
    have a1 := ajets 1
    simp only [iteratedDerivWithin_one] at a1
    rw [a1]
    simpa only [iteratedDerivWithin_one] using
      (fjets 1 (by norm_num)).trans (by simpa only [iteratedDerivWithin_one] using hf1)
  have localRay : ∀ y ∈ Icc 0 L,
      derivWithin (fun z => wc (uS+z)) (Icc 0 L) y*
        derivWithin (fun z => rc (uS+z)) (Icc 0 L) y =
      derivWithin (derivWithin (fun z => rc (uS+z)) (Icc 0 L)) (Icc 0 L) y+
        rc (uS+y)*(derivWithin (fun z => fc (uS+z)) (Icc 0 L) y*
          derivWithin (fun z => fc (uS+z)) (Icc 0 L) y) := by
    intro y hy
    have h1 := jets cw (j := 1) (by norm_num) hy
    have h2 := jets cr (j := 1) (by norm_num) hy
    have h3 := jets cr (j := 2) (by norm_num) hy
    have h4 := jets cf (j := 1) (by norm_num) hy
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    exact ray (uS+y) (maps hy)
  obtain ⟨η,hη,hηL,Ω,r,φ,sol,data,trace,_⟩ := bn07_mixedCorner hΛ hL
    (ha.mono subA) (cr.comp (by fun_prop) maps) (cw.comp (by fun_prop) maps)
    (cf.comp (by fun_prop) maps) (by simpa using hw0) (by simpa using hr0) r1
    (by simpa only [Function.comp_def] using (rjets 2 (by norm_num)).trans hr2)
    (by simpa only [Function.comp_def] using (rjets 3 (by norm_num)).trans hr3)
    (by simpa only [Function.comp_def] using (rjets 4 (by norm_num)).trans hr4)
    (by simpa using hf0) f1
    (by rw [ajets 2]; exact (fjets 2 (by norm_num)).trans hf2)
    (by rw [ajets 3]; exact (fjets 3 (by norm_num)).trans hf3)
    localRay
  have positive : ∀ v ∈ Ioc uS X₂, 0 < rc v := by
    have mono : StrictMonoOn rc (Icc uS X₂) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) cr.continuousOn
        (fun t ht => ((cr.differentiableOn (by norm_num)) t
          (interior_subset ht)).hasDerivWithinAt.mono interior_subset)
        (fun t ht => hder t (interior_subset ht))
    intro v hv
    simpa only [hr0] using mono ⟨le_rfl,hX.le⟩ ⟨hv.1.le,hv.2⟩ hv.1
  refine ⟨η,hη,Ω,r,φ,?_,hder⟩
  refine ⟨by norm_num,hu,hη,?_,?_,ha.of_le (by simp),
    (cr.of_le (by norm_num)).prodMk (cw.prodMk cf),cr,?_,⟨hr0,hr1,hw0⟩,
    positive,sol,?_,?_,?_⟩
  · linarith
  · linarith
  · intro v hv
    have he := ray v hv
    dsimp only [edgeRay]
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    nlinarith only [he]
  · intro p hp hnc
    have hd := data.1 p hp
    exact lt_of_le_of_ne hd.1 (Ne.symm (fun he => hnc (hd.2.mp he)))
  · intro t ht
    have hp : (t,t) ∈ bnc04Domain (uS-η) uS (uS+η) :=
      ⟨ht.1,ht.2,le_rfl,by linarith [ht.2,hη]⟩
    have hc := data.2 (t,t) hp rfl
    exact ⟨(data.1 (t,t) hp).2.mpr rfl,hc.1,hc.2.2.2.2.1,hc.2.1⟩
  · intro v hv
    have hy : v-uS ∈ Icc 0 η := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    obtain ⟨hΩ,hr,hf⟩ := trace (v-uS) hy
    have hv' : uS+(v-uS)=v := by ring
    simp only [Function.comp_apply] at hΩ hr hf
    rw [hv'] at hΩ hr hf
    exact Prod.ext hr (Prod.ext (by rw [hΩ,Real.log_exp]) hf)

end CriticalCollapse.BnChainA

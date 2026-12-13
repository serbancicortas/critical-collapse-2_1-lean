module

public import CriticalCollapse.Proofs.BnChainA.MarchingSchedule
public import CriticalCollapse.Proofs.BnChainA.MarchingTraceBounds
public import CriticalCollapse.Proofs.BnChainA.MarchingStrip

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Goursat GtCore148 B03265 Bnc04b

/-- Graph node BNC09-Rp-LOC#marching, certificate
for the already constructed finite march. Every closed edge constraint,
radius C2 bound, strip restriction, overlap with interior, and termination
clause is recovered from that same solution. This helper does not assert
existence of the solution supplied as its analytic input. -/
theorem bnc09RpLoc_marching_certificate {Λ c H ρ C D : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hD : 0 ≤ D) (hCD : C ≤ D)
    {X S : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hX : IsDoubleNullSolution 3 Λ (bncQuadrant c H)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2))
    (hbase : EqOn X S (Icc (c-H) c ×ˢ Icc c (c+ρ)))
    (hn : Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.2)+
      Inv.fieldCkNorm 2 (bncQuadrant c H) (fun p => (X p).2.1)+
      Inv.fieldCkNorm 3 (bncQuadrant c H) (fun p => (X p).1) ≤ C)
    (hr : ∀ p ∈ bncQuadrant c H, (p.2-p.1)/4 ≤ (X p).1) :
    (∀ p ∈ bncQuadrant c H,
      cornerJetProfile (bncQuadrant c H) (fun p => (X p).1)
        (fun p => (X p).2.1) (fun p => (X p).2.2) p ≤ C) ∧
    let a := aStarGT10 |Λ| (ρ/16) H D
    0 < a ∧ (∀ D' : ℝ, 0 ≤ D' → D' ≤ D →
      a ≤ aStarGT10 |Λ| (ρ/16) H D') ∧ ∃ x : ℕ → ℝ,
      x 0=0 ∧ (∀ k, 0 ≤ x k ∧ x k ≤ H) ∧
      (∀ k, 0 < x (k+1)) ∧
      (∀ k, x (k+1)=min (max (x k-a/2) 0+a) H) ∧
      (∀ k, min (x k+a/2) H ≤ x (k+1)) ∧ x ⌈2*H/a⌉₊=H ∧
      (∀ k, 0 < x k →
        IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ (x k))
          (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2)) ∧
      ∀ k, x k < H →
        let s := max (x k-a/2) 0
        let e := min (s+a) H
        let IL := Icc (c+ρ/2) (c+H)
        let IB := Icc (c-e) (c-s)
        (∀ v ∈ IL, ‖X (c-s,v)‖ ≤ C ∧
          ‖derivWithin (fun t => X (c-s,t)) IL v‖ ≤ C ∧
          (v-(c-s))/4 ≤ (X (c-s,v)).1 ∧ 2*(ρ/16) ≤ (X (c-s,v)).1) ∧
        (∀ v ∈ IL, ∀ j : ℕ, j ≤ 2 →
          |iteratedDerivWithin j (fun z => (X (c-s,z)).1) IL v| ≤ C) ∧
        (∀ u ∈ IB, 2*(ρ/16) ≤ (X (u,c+ρ/2)).1) ∧
        (∀ u ∈ IB, edgeRay IB (fun t => X (t,c+ρ/2)) u=0) ∧
        (∀ v ∈ IL, edgeRay IL (fun t => X (c-s,t)) v=0) ∧
        ∃ W : ℝ × ℝ → ℝ × ℝ × ℝ,
          IsDoubleNullSolution 3 Λ (bncMarchStrip c H ρ s e)
            (fun p => Real.exp (W p).2.1) (fun p => (W p).1) (fun p => (W p).2.2) ∧
          (∀ p ∈ bncMarchStrip c H ρ s e, ρ/16 ≤ (W p).1) ∧
          (∀ v ∈ IL, W (c-s,v)=X (c-s,v)) ∧
          (∀ u ∈ IB, W (u,c+ρ/2)=X (u,c+ρ/2)) ∧
          EqOn W X (bncMarchStrip c H ρ s e) ∧
          EqOn W S (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ)) ∧
          (interior (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ))).Nonempty ∧
          (0 < x k → (interior
            (Icc (c-x k) (c-s) ×ˢ Icc (c+ρ/2) (c+H))).Nonempty) ∧
          (0 < x k → EqOn W X
            (Icc (c-x k) (c-s) ×ˢ Icc (c+ρ/2) (c+H))) ∧
          min (x k+a/2) H ≤ e := by
  have hH : 0 < H := hρ.trans hρH
  let Q := bncQuadrant c H
  have huQ := (Bnc04d.bnc0904_closed_calculus c hH).1
  have hcQ := (Bnc04d.bnc0904_closed_calculus c hH).2
  have hclQ : Q ⊆ closure (interior Q) :=
    (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      ⟨c-H,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
      ⟨c,⟨le_rfl,by linarith⟩,c+H,⟨by linarith,le_rfl⟩,by linarith⟩).2
  have cw : ContDiffOn ℝ 3 (fun p => (X p).2.1) Q := by
    have hh := hX.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
    have he : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
      funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have cr : ContDiffOn ℝ 3 (fun p => (X p).1) Q := hX.2.2.2.1.of_le (by norm_num)
  have cp : ContDiffOn ℝ 2 (fun p => (X p).2.2) Q := hX.2.2.2.2.1.of_le (by norm_num)
  refine ⟨fun p hp => (bnc0903_profile_le_norms hcQ huQ hclQ cr
    (cw.of_le (by norm_num)) cp hp).trans hn,?_⟩
  intro a
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) (by positivity) hH.le hD
  obtain ⟨x,hx0,hbounds,hxpos,hxnext,hprogress,hend⟩ :=
    bnc09RpLoc_marching_schedule ha hH
  refine ⟨ha,?_,x,hx0,hbounds,hxpos,hxnext,hprogress,hend,?_,?_⟩
  · intro D' hD' hD'D
    exact aStarGT10_mono le_rfl (abs_nonneg _) le_rfl (by positivity)
      le_rfl hH.le hD'D hD'
  · intro k hx
    have huB := (uniqueDiffOn_Icc (by linarith : c-H<c)).prod
      (uniqueDiffOn_Icc (by linarith : c<c+ρ))
    have huR := (uniqueDiffOn_Icc (by linarith : c-x k<c)).prod
      (uniqueDiffOn_Icc (by linarith : c<c+H))
    apply Model2.isDoubleNullSolution_mono hX
    · intro p hp
      rcases hp with hp | hp
      · exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
      · exact ⟨⟨by linarith [hp.1.1,(hbounds k).2],hp.1.2⟩,hp.2⟩
    · intro p hp
      rcases hp with hp | hp
      · exact (huB p hp).mono subset_union_left
      · exact (huR p hp).mono subset_union_right
  · intro k hxH s e IL IB
    have hs : 0 ≤ s := le_max_right _ _
    have hsx : s ≤ x k := max_le (by linarith) (hbounds k).1
    have hsH : s < H := hsx.trans_lt hxH
    have hse : s < e := lt_min (by linarith) hsH
    have heH : e ≤ H := min_le_right _ _
    have hxe : x k ≤ e := le_min
      (by linarith [le_max_left (x k-a/2) 0]) (hbounds k).2
    have hIL : c+ρ/2 < c+H := by linarith
    have subW : bncMarchStrip c H ρ s e ⊆ Q := by
      intro p hp
      exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1],hp.2.2⟩⟩
    have huW := (uniqueDiffOn_Icc (by linarith : c-e<c-s)).prod (uniqueDiffOn_Icc hIL)
    have solW := Model2.isDoubleNullSolution_mono hX subW huW
    have mapL : MapsTo (fun v => (c-s,v)) IL Q := by
      intro v hv
      exact subW ⟨⟨by linarith,le_rfl⟩,hv⟩
    have mapB : MapsTo (fun u => (u,c+ρ/2)) IB Q := by
      intro u hu
      exact subW ⟨hu,le_rfl,hIL.le⟩
    have lowL (v : ℝ) (hv : v ∈ IL) := hr (c-s,v) (mapL hv)
    have lowB (u : ℝ) (hu : u ∈ IB) := hr (u,c+ρ/2) (mapB hu)
    have traces := bnc09RpLoc_trace_constraints
      (by linarith : c-s ≠ c-e) (by linarith : c+ρ/2 ≠ c+H)
      (by simpa only [uIcc_of_ge (by linarith : c-e ≤ c-s),uIcc_of_le hIL.le,bncMarchStrip] using solW)
    have rayB : ∀ u ∈ IB, edgeRay IB (fun t => X (t,c+ρ/2)) u=0 := by
      simpa only [uIcc_of_ge (by linarith : c-e ≤ c-s),Prod.eta] using traces.1
    have rayL : ∀ v ∈ IL, edgeRay IL (fun t => X (c-s,t)) v=0 := by
      simpa only [uIcc_of_le hIL.le,Prod.eta] using traces.2
    have edge := (bnc09RpLoc_edge_norms hcQ huQ hclQ cr
      (cw.of_le (by norm_num)) cp hIL hn).2 mapL
    have nr : Inv.fieldCkNorm 3 Q (fun p => (X p).1) ≤ C := by
      linarith [Inv.fieldCkNorm_nonneg 2 Q (fun p => (X p).2.1),
        Inv.fieldCkNorm_nonneg 2 Q (fun p => (X p).2.2)]
    have cx : ContDiffOn ℝ 3 X Q := by
      simpa only [Prod.eta] using cr.prodMk (cw.prodMk hX.2.2.2.2.1)
    have edgeB := (bnc09RpLoc_edge_norms hcQ huQ hclQ cr
      (cw.of_le (by norm_num)) cp (by linarith : c-e<c-s) hn).1 mapB
    have margin (p : ℝ × ℝ) (hp : p ∈ bncMarchStrip c H ρ s e) :
        ρ/16 ≤ (X p).1 := by
      have hh := hr p (subW hp)
      linarith [hp.1.2,hp.2.1]
    obtain ⟨W,hW,hrW,wL,wB,unique⟩ := bnc09RpLoc_new_strip hρ hρH hD hs hsH
      (fun u => X (u,c+ρ/2)) (fun v => X (c-s,v)) rfl
      (fun v hv => by linarith [lowL v hv,hv.1])
      (cx.comp (by fun_prop) mapB) (cx.comp (by fun_prop) mapL)
      (hX.2.2.2.1.comp (by fun_prop) mapB) (hX.2.2.2.1.comp (by fun_prop) mapL)
      (fun u hu => (edgeB u hu).2.trans hCD)
      (fun v hv => ⟨(edge v hv).1.trans hCD,(edge v hv).2.trans hCD⟩) rayB rayL
    have eqWX : EqOn W X (bncMarchStrip c H ρ s e) := by
      have cmp := unique (fun p => Real.exp (X p).2.1) (fun p => (X p).1)
        (fun p => (X p).2.2) solW margin (fun _ _ => ⟨rfl,rfl,rfl⟩)
        (fun _ _ => ⟨rfl,rfl,rfl⟩)
      intro p hp
      have hh := cmp p hp
      exact Prod.ext hh.2.1.symm (Prod.ext (Real.exp_injective hh.1).symm hh.2.2.symm)
    refine ⟨?_,?_,?_,rayB,rayL,W,hW,hrW,wL,wB,eqWX,?_,?_,?_,?_,?_⟩
    · intro v hv
      exact ⟨(edge v hv).1,(edge v hv).2,lowL v hv,by linarith [lowL v hv,hv.1]⟩
    · intro v hv j hj
      exact (bnc09RpLoc_radius_edge_C2 hcQ huQ hclQ cr hIL mapL v hv j hj).trans nr
    · intro u hu
      linarith [lowB u hu,hu.2]
    · intro p hp
      exact (eqWX ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩).trans
        (hbase ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
          ⟨by linarith [hp.2.1],hp.2.2⟩⟩)
    · refine ⟨((c-e+c-s)/2,(c+ρ/2+c+ρ)/2),?_⟩
      simp only [interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
      constructor <;> constructor <;> linarith
    · intro hx
      have hsx' : s < x k := max_lt (by linarith) hx
      refine ⟨((c-x k+c-s)/2,(c+ρ/2+c+H)/2),?_⟩
      simp only [interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]
      constructor <;> constructor <;> linarith
    · intro _ p hp
      exact eqWX ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2⟩
    · exact Bnc293.bnc09RpLoc_march_step _ _ _

end CriticalCollapse.BnChainA

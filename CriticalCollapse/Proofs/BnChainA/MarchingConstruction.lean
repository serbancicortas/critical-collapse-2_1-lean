module

public import CriticalCollapse.Proofs.BnChainA.MarchingAdvance
public import CriticalCollapse.Proofs.BnChainA.MarchingFirst
public import CriticalCollapse.Proofs.BnChainA.MarchingEdgeNorms

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Goursat GtCore148 B03265

/-- Graph node BNC09-Rp-LOC#marching, complete analytic strip induction
. With a fixed reference and the uniform partial
rectangle estimate, constructs the approximant on the whole Q_H.
The reference, cone and partial-rectangle estimates are explicit analytic
inputs here; the canonical-family application supplies them from the
landed source estimates. No extension or overlap agreement is an input. -/
theorem bnc09RpLoc_marching_construction {Λ c H ρ C KL KC : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hC : 0 ≤ C) (hKL : 0 ≤ KL) (hKC : 0 ≤ KC)
    {T : Set (ℝ × ℝ)} (hcT : IsCompact T) (huT : UniqueDiffOn ℝ T)
    (hclT : T ⊆ closure (interior T))
    {S : ℝ × ℝ → ℝ × ℝ × ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    (hS : IsDoubleNullSolution 3 Λ T (fun p => Real.exp (S p).2.1)
      (fun p => (S p).1) (fun p => (S p).2.2))
    (hST : Icc (c-H) c ×ˢ Icc c (c+ρ) ⊆ T)
    (hSnorm : Inv.fieldCkNorm 2 T (fun p => (S p).2.2)+
      Inv.fieldCkNorm 2 T (fun p => (S p).2.1)+
      Inv.fieldCkNorm 3 T (fun p => (S p).1) ≤ KL)
    (hSr : ∀ p ∈ T, (p.2-p.1)/4 ≤ (S p).1)
    (hnear : ∀ v ∈ Icc c (c+ρ), S (c,v)=XL v)
    (hXL : ContDiffOn ℝ 3 XL (Icc c (c+H)))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc c (c+H)))
    (hXLr : ∀ v ∈ Icc c (c+H), (v-c)/4 ≤ (XL v).1)
    (hRay : ∀ v ∈ Icc c (c+H), edgeRay (Icc c (c+H)) XL v=0)
    (hXLnorm : ∀ v ∈ Icc (c+ρ/2) (c+H), ‖XL v‖ ≤ KC+1 ∧
      ‖derivWithin XL (Icc (c+ρ/2) (c+H)) v‖ ≤ KC+1)
    (estimate : ∀ x : ℝ, 0 < x → x ≤ H → ∀ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ x)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) →
      EqOn X S (Icc (c-H) c ×ˢ Icc c (c+ρ)) →
      (∀ v ∈ Icc c (c+H), X (c,v)=XL v) →
      Inv.fieldCkNorm 2 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).2.2)+
        Inv.fieldCkNorm 2 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).2.1)+
        Inv.fieldCkNorm 3 (Icc (c-x) c ×ˢ Icc c (c+H)) (fun p => (X p).1) ≤ C ∧
      (∀ p ∈ bncMarchDomain c H ρ x, (p.2-p.1)/4 ≤ (X p).1)) :
    ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution 3 Λ (Icc (c-H) c ×ˢ Icc c (c+H))
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      EqOn X S (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∧
      (∀ v ∈ Icc c (c+H), X (c,v)=XL v) ∧
      Inv.fieldCkNorm 2 (Icc (c-H) c ×ˢ Icc c (c+H)) (fun p => (X p).2.2)+
        Inv.fieldCkNorm 2 (Icc (c-H) c ×ˢ Icc c (c+H)) (fun p => (X p).2.1)+
        Inv.fieldCkNorm 3 (Icc (c-H) c ×ˢ Icc c (c+H)) (fun p => (X p).1) ≤ C ∧
      (∀ p ∈ Icc (c-H) c ×ˢ Icc c (c+H), (p.2-p.1)/4 ≤ (X p).1) := by
  have hH : 0 < H := hρ.trans hρH
  let D := C+KL+KC+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; linarith
  have hKD : KL ≤ D := by dsimp [D]; linarith
  have hKCD : KC+1 ≤ D := by dsimp [D]; linarith
  let a := aStarGT10 |Λ| (ρ/16) H D
  have ha : 0 < a := aStarGT10_pos (abs_nonneg _) (by positivity) hH.le hD
  let B := Icc (c-H) c ×ˢ Icc c (c+ρ)
  have cwT : ContDiffOn ℝ 3 (fun p => (S p).2.1) T := by
    have hh := hS.2.2.1.log (fun p _ => (Real.exp_pos (S p).2.1).ne')
    have he : (fun p => Real.log (Real.exp (S p).2.1))=(fun p => (S p).2.1) :=
      funext (fun _ => Real.log_exp _)
    rwa [he] at hh
  have dataB {X : ℝ × ℝ → ℝ × ℝ × ℝ} (heq : EqOn X S B)
      {s e : ℝ} (hs : 0 ≤ s) (hse : s < e) (heH : e ≤ H) :
      ∀ u ∈ Icc (c-e) (c-s),
        ‖derivWithin (fun t => X (t,c+ρ/2)) (Icc (c-e) (c-s)) u‖ ≤ D := by
    have hm : MapsTo (fun u => (u,c+ρ/2)) (Icc (c-e) (c-s)) T := by
      intro u hu
      exact hST ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,by linarith,by linarith⟩
    have hn := (bnc09RpLoc_edge_norms hcT huT hclT (hS.2.2.2.1.of_le (by norm_num))
      (cwT.of_le (by norm_num)) (hS.2.2.2.2.1.of_le (by norm_num))
      (by linarith : c-e<c-s) hSnorm).1 hm
    have ht : EqOn (fun u => X (u,c+ρ/2)) (fun u => S (u,c+ρ/2)) (Icc (c-e) (c-s)) := by
      intro u hu
      exact heq ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,by linarith,by linarith⟩
    intro u hu
    rw [derivWithin_congr ht (ht hu)]
    exact (hn u hu).2.trans hKD
  let P := fun x => ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
    IsDoubleNullSolution 3 Λ (bncMarchDomain c H ρ x)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
    EqOn X S B ∧ (∀ v ∈ Icc c (c+H), X (c,v)=XL v)
  have first : P (min a H) := by
    have huB : UniqueDiffOn ℝ B :=
      (uniqueDiffOn_Icc (by linarith : c-H<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+ρ))
    obtain ⟨X,hX,heq,hcone,_,_⟩ := bnc09RpLoc_march_first hρ hρH hD S XL
      (Model2.isDoubleNullSolution_mono hS hST huB)
      (fun p hp => hSr p (hST hp)) hnear hXL hrXL hXLr hRay
      (by simpa only [sub_zero,a] using
        dataB (fun _ _ => rfl) le_rfl (lt_min ha hH) (min_le_right _ _))
      (fun v hv => ⟨(hXLnorm v hv).1.trans hKCD,(hXLnorm v hv).2.trans hKCD⟩)
    exact ⟨X,hX,heq,hcone⟩
  have step : ∀ x, 0 < x → x < H → P x → P (min (max (x-a/2) 0+a) H) := by
    intro x hx hxH hp
    obtain ⟨X,hX,heq,hcone⟩ := hp
    obtain ⟨hn,hr⟩ := estimate x hx hxH.le X hX heq hcone
    let s := max (x-a/2) 0
    let e := min (s+a) H
    have hs : 0 ≤ s := le_max_right _ _
    have hsx : s < x := max_lt (by linarith) hx
    have hse : s < e := lt_min (by linarith) (hsx.trans hxH)
    have heH : e ≤ H := min_le_right _ _
    let R := Icc (c-x) c ×ˢ Icc c (c+H)
    have huR : UniqueDiffOn ℝ R :=
      (uniqueDiffOn_Icc (by linarith : c-x<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+H))
    have hclR : R ⊆ closure (interior R) :=
      (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
        ⟨c-x,⟨le_rfl,by linarith⟩,c,⟨by linarith,le_rfl⟩,by linarith⟩
        ⟨c,⟨le_rfl,by linarith⟩,c+H,⟨by linarith,le_rfl⟩,by linarith⟩).2
    have solR := Model2.isDoubleNullSolution_mono hX (show R ⊆ bncMarchDomain c H ρ x from subset_union_right) huR
    have cwR : ContDiffOn ℝ 3 (fun p => (X p).2.1) R := by
      have hh := solR.2.2.1.log (fun p _ => (Real.exp_pos (X p).2.1).ne')
      have he : (fun p => Real.log (Real.exp (X p).2.1))=(fun p => (X p).2.1) :=
        funext (fun _ => Real.log_exp _)
      rwa [he] at hh
    have hm : MapsTo (fun v => (c-s,v)) (Icc (c+ρ/2) (c+H)) R := by
      intro v hv
      exact ⟨⟨by linarith,by linarith⟩,by linarith [hv.1],hv.2⟩
    have dl := (bnc09RpLoc_edge_norms (isCompact_Icc.prod isCompact_Icc) huR hclR
      (solR.2.2.2.1.of_le (by norm_num)) (cwR.of_le (by norm_num))
      (solR.2.2.2.2.1.of_le (by norm_num)) (by linarith : c+ρ/2<c+H) hn).2 hm
    obtain ⟨Z,hZ,hZX,_,_,_⟩ := bnc09RpLoc_march_advance hρ hρH hD hx hxH X hX hr
      (dataB heq hs hse heH)
      (fun v hv => ⟨(dl v hv).1.trans hCD,(dl v hv).2.trans hCD⟩)
    refine ⟨Z,hZ,?_,?_⟩
    · intro p hp
      exact (hZX (Or.inl hp)).trans (heq hp)
    · intro v hv
      exact (hZX (Or.inr ⟨⟨by linarith,le_rfl⟩,hv⟩)).trans (hcone v hv)
  obtain ⟨X,hX,heq,hcone⟩ := bnc09RpLoc_finite_march ha hH P first step
  obtain ⟨hn,hr⟩ := estimate H hH le_rfl X hX heq hcone
  have domain : bncMarchDomain c H ρ H=Icc (c-H) c ×ˢ Icc c (c+H) := by
    apply union_eq_right.mpr
    intro p hp
    exact ⟨hp.1,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  exact ⟨X,domain ▸ hX,heq,hcone,hn,fun p hp => hr p (domain.symm ▸ hp)⟩

end CriticalCollapse.BnChainA

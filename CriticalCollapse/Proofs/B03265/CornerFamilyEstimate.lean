module

public import CriticalCollapse.Proofs.B03265.CornerDataEdges
public import CriticalCollapse.Proofs.B03265.CornerUniqueness
public import CriticalCollapse.Proofs.B03265.CornerNondegenerate

@[expose] public section
namespace CriticalCollapse.B03265
open Set GGGou2

/-- Graph node BNC09-03, uniform source-data assembly: the source C² bound and order-two agreement, the incoming
C³/C⁴ data, and the normalized centre give all four clauses directly.
The actual uniqueness cap is fixed before the compact family, epsilon,
rectangle or fields. The source-bound premises are discharged separately
for the actual Sigma family. -/
theorem bnc0903_of_uniform_source (Λ KL KC : ℝ) (hΛ : Λ < 0)
    (hKL : 0 ≤ KL) (hKC : 0 ≤ KC) :
    ∃ C : ℝ, 0 < C ∧ ∀ η0 : ℝ, 0 < η0 →
      ∃ η2 : ℝ, 0 < η2 ∧ η2 ≤ η0 ∧
        η2 ≤ cornerUniquenessSize Λ (max C KL) ∧
      ∀ (J : Set ℝ), IsCompact J → ∀ ε ∈ J,
      ∀ c x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ η2 →
      ∀ (S : Set (ℝ × ℝ)) (ΩS rS φS Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ S ΩS rS φS → IsCompact S →
      S ⊆ closure (interior S) →
      Inv.fieldCkNorm 2 S φS ≤ KL →
      Inv.fieldCkNorm 2 S (fun p => Real.log (ΩS p)) ≤ KL →
      rS (c,c)=0 → partialU S rS (c,c)=-(1/2:ℝ) → partialV S rS (c,c)=(1/2:ℝ) →
      (∀ u ∈ Icc (c-x) c, (u,c) ∈ S) →
      IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ →
      (∀ u ∈ Icc (c-x) c, ∀ w : List Bool, w.length ≤ 2 →
        wordPartial (cornerNullRectangle c x y) w r (u,c)=wordPartial S w rS (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w (fun p => Real.log (Ω2 p)) (u,c)=
          wordPartial S w (fun p => Real.log (ΩS p)) (u,c) ∧
        wordPartial (cornerNullRectangle c x y) w φ (u,c)=wordPartial S w φS (u,c)) →
      ContDiffOn ℝ 3 (fun t => φ (c,c+t)) (Icc 0 y) →
      ContDiffOn ℝ 3 (fun t => Real.log (Ω2 (c,c+t))) (Icc 0 y) →
      ContDiffOn ℝ 4 (fun t => r (c,c+t)) (Icc 0 y) →
      YClass.ckNorm 3 y (fun t => φ (c,c+t))+
        YClass.ckNorm 3 y (fun t => Real.log (Ω2 (c,c+t)))+
        YClass.ckNorm 4 y (fun t => r (c,c+t)) ≤ KC+1 →
      Inv.fieldCkNorm 2 (cornerNullRectangle c x y) φ+
        Inv.fieldCkNorm 2 (cornerNullRectangle c x y) (fun p => Real.log (Ω2 p))+
        Inv.fieldCkNorm 3 (cornerNullRectangle c x y) r ≤ C ∧
      (∀ p ∈ cornerNullRectangle c x y,
        (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
        -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
        (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
        partialV (cornerNullRectangle c x y) r p ≤ 1) ∧
      (∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p) ∧
      (∀ p ∈ cornerNullRectangle c x y, C⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ C) := by
  let B := max KL (KC+1)
  have hB : 0 ≤ B := hKL.trans (le_max_left _ _)
  have hLB : KL ≤ B := le_max_left _ _
  have hCB : KC+1 ≤ B := le_max_right _ _
  obtain ⟨C,hC,hw⟩ := bnc0903_uniform_bounds_of_edge_jets Λ B hΛ hB
  refine ⟨C,hC,?_⟩
  intro η0 hη0
  have hN : 0 ≤ max C KL := hKL.trans (le_max_right _ _)
  obtain ⟨η2,hη2,hη20,hη2u,H⟩ := hw η0 (cornerUniquenessSize Λ (max C KL)) hη0
    (bnc0903_uniquenessSize_pos hΛ hN)
  refine ⟨η2,hη2,hη20,hη2u,?_⟩
  intro J _hJ ε _hε c x y hx hy hs S ΩS rS φS Ω2 r φ hS hc hcl nf nw
    hr0 hU0 hV0 hES hX he hφtr hωtr _hrtr htr
  obtain ⟨hx',hy'⟩ := bnc0903_rectangle_nondegenerate hx hy hX.2.1
  have hωS : ContDiffOn ℝ 2 (fun p => Real.log (ΩS p)) S :=
    hS.2.2.1.log (fun p hp => (hS.2.2.2.2.2.1 p hp).ne')
  have hωX : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) (cornerNullRectangle c x y) :=
    hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')
  have hfE (u : ℝ) (hu : u ∈ Icc (c-x) c) (w : List Bool) (hw : w.length ≤ 2) :
      |wordPartial (cornerNullRectangle c x y) w φ (u,c)| ≤ B := by
    rw [(he u hu w hw).2.2]
    exact ((bnc0903_word_le_ckNorm hc hS.2.1 hcl hS.2.2.2.2.1 w hw (hES u hu)).trans nf).trans hLB
  have hwE (u : ℝ) (hu : u ∈ Icc (c-x) c) (w : List Bool) (hw : w.length ≤ 2) :
      |wordPartial (cornerNullRectangle c x y) w (fun p => Real.log (Ω2 p)) (u,c)| ≤ B := by
    rw [(he u hu w hw).2.1]
    exact ((bnc0903_word_le_ckNorm hc hS.2.1 hcl hωS w hw (hES u hu)).trans nw).trans hLB
  have h0I : c ∈ Icc (c-x) c := ⟨by linarith,le_rfl⟩
  have hr : r (c,c)=0 := (he c h0I [] (by decide)).1.trans hr0
  have hU : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ) :=
    (he c h0I [true] (by decide)).1.trans hU0
  have hV : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ) :=
    (he c h0I [false] (by decide)).1.trans hV0
  have nφ : YClass.ckNorm 3 y (fun t => φ (c,c+t)) ≤ KC+1 := by
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := y) (f := fun t => Real.log (Ω2 (c,c+t))),
      YClass.ckNorm_nonneg (k := 4) (ℓ := y) (f := fun t => r (c,c+t))]
  have nω : YClass.ckNorm 3 y (fun t => Real.log (Ω2 (c,c+t))) ≤ KC+1 := by
    linarith [YClass.ckNorm_nonneg (k := 3) (ℓ := y) (f := fun t => φ (c,c+t)),
      YClass.ckNorm_nonneg (k := 4) (ℓ := y) (f := fun t => r (c,c+t))]
  have hφE2 := bnc0903_incoming_bounds hx' hy' hX.2.2.2.2.1 hφtr (nφ.trans hCB)
  have hωE2 := bnc0903_incoming_bounds hx' hy' hωX hωtr (nω.trans hCB)
  apply H c x y hx' hy' hs hX hr hU hV
    (hfE c h0I [] (by decide)) (hwE c h0I [] (by decide))
  · intro u hu
    exact ⟨hfE u hu [true] (by decide),hfE u hu [true,true] (by decide),
      hfE u hu [true,false] (by decide),hwE u hu [true] (by decide),
      hwE u hu [true,true] (by decide)⟩
  · intro v hv
    have ht : v-c ∈ Icc 0 y := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have ep : c+(v-c)=v := by ring
    obtain ⟨_,hf1,hf2⟩ := hφE2 (v-c) ht
    obtain ⟨_,hw1,hw2⟩ := hωE2 (v-c) ht
    rw [ep] at hf1 hf2 hw1 hw2
    exact ⟨hf1,hf2,hw1,hw2⟩

end CriticalCollapse.B03265

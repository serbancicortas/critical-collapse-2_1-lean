module

public import CriticalCollapse.Proofs.P66ExtB.CommonData
public import CriticalCollapse.Proofs.ExtOwnerD.Jet
public import CriticalCollapse.Proofs.Ren227.Domain
public import CriticalCollapse.Proofs.Bt233.Edges

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-CORNER, C2 (P66-CLOSE section 4): actual jets on a
relatively open development equal the closed-strip jets. A compact collar
is obtained internally, and initialization follows from the attained
outgoing data. No exterior full-rectangle existence is used. -/
theorem developmentCornerJets {k : ℕ} {a b lo W Λ : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W)
    {D : Set (ℝ × ℝ)} {Ωpos rpos φpos Ωneg rneg φneg : ℝ × ℝ → ℝ}
    {dφ dω dr : ℝ → ℝ}
    (hrel : ∃ O, IsOpen O ∧ D = O ∩ (Icc a b ×ˢ Icc 0 W))
    (hbottom : ∀ u ∈ Icc a b, (u,0) ∈ D)
    (houtgoing : ∀ w ∈ Icc 0 W, (b,w) ∈ D)
    (hAbove : IsDoubleNullSolution k Λ D Ωpos rpos φpos)
    (hrAbove : ∀ p ∈ D, 0 < rpos p)
    (hBelow : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc lo 0) Ωneg rneg φneg)
    (hrBelow : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rneg p)
    (hCorner :
      (∀ j ≤ k, ((partialV (Icc a b ×ˢ Icc lo 0))^[j] φneg) (b,0) =
        iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
      (∀ j ≤ k, ((partialV (Icc a b ×ˢ Icc lo 0))^[j] (fun p => Real.log (Ωneg p))) (b,0) =
        iteratedDerivWithin j dω (Icc 0 W) 0) ∧
      (∀ j ≤ k+1, ((partialV (Icc a b ×ˢ Icc lo 0))^[j] rneg) (b,0) =
        iteratedDerivWithin j dr (Icc 0 W) 0))
    (hOutgoingAbove : ∀ w ∈ Icc 0 W,
      φpos (b,w) = dφ w ∧ Real.log (Ωpos (b,w)) = dω w ∧ rpos (b,w) = dr w)
    (hIngoing : ∀ u ∈ Icc a b,
      Ωpos (u,0) = Ωneg (u,0) ∧ rpos (u,0) = rneg (u,0) ∧ φpos (u,0) = φneg (u,0)) :
    let N := Icc a b ×ˢ Icc lo 0
    ∀ u ∈ Icc a b,
      (∀ j ≤ k, ((partialV D)^[j] φpos) (u,0) = ((partialV N)^[j] φneg) (u,0)) ∧
      (∀ j ≤ k, ((partialV D)^[j] (fun p => Real.log (Ωpos p))) (u,0) =
        ((partialV N)^[j] (fun p => Real.log (Ωneg p))) (u,0)) ∧
      (∀ j ≤ k+1, ((partialV D)^[j] rpos) (u,0) = ((partialV N)^[j] rneg) (u,0)) := by
  let N := Icc a b ×ˢ Icc lo (0 : ℝ)
  have hωAbove : ContDiffOn ℝ k (fun p => Real.log (Ωpos p)) D :=
    hAbove.2.2.1.log (fun p hp => (hAbove.2.2.2.2.2.1 p hp).ne')
  obtain ⟨hφ,hω,hr⟩ := hCorner
  obtain ⟨t,ht,htW,hstrip⟩ := Ren227.exists_bottomStrip hW hrel hbottom
  let Q := Icc a b ×ˢ Icc (0 : ℝ) t
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc ht)
  have hsQ := Model2.isDoubleNullSolution_mono hAbove hstrip hQ
  have hRes {m j : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ m F D)
      (hj : j ≤ m) (u : ℝ) (hu : u ∈ Icc a b) :
      ((partialV Q)^[j] F) (u,0) = ((partialV D)^[j] F) (u,0) :=
    Ren227.iterate_partialV_subset hstrip hQ hAbove.2.1 hF hj ⟨hu,le_rfl,ht.le⟩
  have aboveJets {m : ℕ} {F : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
      (hF : ContDiffOn ℝ m F D) (hd : ∀ w ∈ Icc 0 W, F (b,w) = d w) :
      ∀ j ≤ m, ((partialV D)^[j] F) (b,0) = iteratedDerivWithin j d (Icc 0 W) 0 := by
    intro j hj
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hW) hAbove.2.1 houtgoing j
      (hF.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hW.le⟩,
      iteratedDerivWithin_congr hd ⟨le_rfl,hW.le⟩]
  have hφAbove := aboveJets hAbove.2.2.2.2.1 (fun w hw => (hOutgoingAbove w hw).1)
  have hωAboveJets := aboveJets hωAbove (fun w hw => (hOutgoingAbove w hw).2.1)
  have hrAboveJets := aboveJets hAbove.2.2.2.1 (fun w hw => (hOutgoingAbove w hw).2.2)
  let M : Bnc04b.AuxiliaryJetInterface k Λ := {
    a := a, b := b, x0 := 0, J := Icc 0 t, K := Icc lo 0,
    ab := hab, ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
    nontrivJ := ⟨0,⟨le_rfl,ht.le⟩,t,⟨ht.le,le_rfl⟩,ht.ne⟩,
    nontrivK := ⟨lo,⟨le_rfl,hlo.le⟩,0,⟨hlo.le,le_rfl⟩,hlo.ne⟩,
    memJ := ⟨le_rfl,ht.le⟩, memK := ⟨hlo.le,le_rfl⟩,
    left := { Ω2 := Ωpos, r := rpos, φ := φpos, solution := hsQ, radius_pos := fun p hp => hrAbove p (hstrip hp) },
    right := { Ω2 := Ωneg, r := rneg, φ := φneg, solution := hBelow, radius_pos := hrBelow },
    lapse := fun u hu => (hIngoing u hu).1,
    radius := fun u hu => (hIngoing u hu).2.1,
    scalar := fun u hu => (hIngoing u hu).2.2 }
  have hTransport := ExtOwnerD.p52pJet_determined M
    (fun j hj => (hRes hAbove.2.2.2.2.1 hj b (right_mem_Icc.mpr hab.le)).trans
      ((hφAbove j hj).trans (hφ j hj).symm))
    (fun j hj => (hRes hωAbove hj b (right_mem_Icc.mpr hab.le)).trans
      ((hωAboveJets j hj).trans (hω j hj).symm))
    (by
      simpa only [Function.iterate_one,iteratedDerivWithin_one] using
        ((hRes hAbove.2.2.2.1 (show 1 ≤ k+1 by omega) b (right_mem_Icc.mpr hab.le)).trans
          ((hrAboveJets 1 (by omega)).trans (hr 1 (by omega)).symm)))
  dsimp only
  intro u hu
  have hh := hTransport u hu
  refine ⟨?_,?_,?_⟩
  · intro j hj
    exact (hRes hAbove.2.2.2.2.1 hj u hu).symm.trans (hh.2.2 j hj)
  · intro j hj
    exact (hRes hωAbove hj u hu).symm.trans (hh.2.1 j hj)
  · intro j hj
    exact (hRes hAbove.2.2.2.1 hj u hu).symm.trans (hh.1 j hj)

end CriticalCollapse.P66ExtB

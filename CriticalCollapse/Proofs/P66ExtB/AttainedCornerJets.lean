module

public import CriticalCollapse.Proofs.P66ExtB.CommonData
public import CriticalCollapse.Proofs.ExtOwnerD.Jet

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-CORNER (P66-CLOSE §4 C1-C3), before exterior existence:
construct the corner jets and all three Taylor bounds from the closed
negative strip and the common smooth prescribed datum. Every compatible
class-two or class-three exterior solution has exactly those jets along
the entire seam. The B-jets are the derivatives of each quantified development. Their
initial values are derived from outgoing data attainment inside the proof.
The theorem requires no exterior solution to obtain
its first four clauses. CommonData proves the datum regularity for the
actual integral chart; the source predecessor instantiations remain. -/
theorem cornerJets_of_attained_data {a b lo W Λ C U β : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hC : 0 ≤ C)
    {Ωneg rneg φneg : ℝ × ℝ → ℝ} {dφ dω dr : ℝ → ℝ}
    (hBelow : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ωneg rneg φneg)
    (hrBelow : ∀ p ∈ Icc a b ×ˢ Icc lo 0, 0 < rneg p)
    (hDataφ : ContDiffOn ℝ 3 dφ (Icc lo W))
    (hDataω : ContDiffOn ℝ 3 dω (Icc lo W))
    (hDatar : ContDiffOn ℝ 4 dr (Icc lo W))
    (hOutgoingBelow : ∀ w ∈ Icc lo 0,
      φneg (b,w) = dφ w ∧ Real.log (Ωneg (b,w)) = dω w ∧ rneg (b,w) = dr w)
    (hThird : ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin 3 dφ (Icc 0 W) w| ≤ C*|U|^(3*β)) :
    let N := Icc a b ×ˢ Icc lo 0
    (∀ j ≤ 3, ((partialV N)^[j] φneg) (b,0) = iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
    (∀ j ≤ 3, ((partialV N)^[j] (fun p => Real.log (Ωneg p))) (b,0) =
      iteratedDerivWithin j dω (Icc 0 W) 0) ∧
    (∀ j ≤ 4, ((partialV N)^[j] rneg) (b,0) = iteratedDerivWithin j dr (Icc 0 W) 0) ∧
    (let ψ := exteriorPsi dφ (fun j => ((partialV N)^[j] φneg) (b,0))
      ∀ w ∈ Icc 0 W,
        |ψ w| ≤ C*w^3*|U|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ C*w^2*|U|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ C*w*|U|^(3*β)) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 3 → ∀ Ωpos rpos φpos : ℝ × ℝ → ℝ,
      let P := Icc a b ×ˢ Icc 0 W
      IsDoubleNullSolution k Λ P Ωpos rpos φpos →
      (∀ p ∈ P, 0 < rpos p) →
      (∀ w ∈ Icc 0 W,
        φpos (b,w) = dφ w ∧ Real.log (Ωpos (b,w)) = dω w ∧ rpos (b,w) = dr w) →
      (∀ u ∈ Icc a b,
        Ωpos (u,0) = Ωneg (u,0) ∧ rpos (u,0) = rneg (u,0) ∧ φpos (u,0) = φneg (u,0)) →
      ∀ u ∈ Icc a b,
        (∀ j ≤ k, ((partialV P)^[j] φpos) (u,0) = ((partialV N)^[j] φneg) (u,0)) ∧
        (∀ j ≤ k, ((partialV P)^[j] (fun p => Real.log (Ωpos p))) (u,0) =
          ((partialV N)^[j] (fun p => Real.log (Ωneg p))) (u,0)) ∧
        (∀ j ≤ k+1, ((partialV P)^[j] rpos) (u,0) = ((partialV N)^[j] rneg) (u,0))) := by
  let N := Icc a b ×ˢ Icc lo (0 : ℝ)
  have hωBelow : ContDiffOn ℝ 3 (fun p => Real.log (Ωneg p)) N :=
    hBelow.2.2.1.log (fun p hp => (hBelow.2.2.2.2.2.1 p hp).ne')
  have hφ := corner_traceJets hab hlo hW hBelow.2.2.2.2.1 hDataφ
    (fun w hw => (hOutgoingBelow w hw).1)
  have hω := corner_traceJets hab hlo hW hωBelow hDataω
    (fun w hw => (hOutgoingBelow w hw).2.1)
  have hr := corner_traceJets hab hlo hW hBelow.2.2.2.1 hDatar
    (fun w hw => (hOutgoingBelow w hw).2.2)
  refine ⟨hφ,hω,hr,?_,?_⟩
  · exact renormalizedPsiEps_fromClosedStrip hab hlo hW hC hBelow.2.2.2.2.1
      hDataφ (fun w hw => (hOutgoingBelow w hw).1) hThird
  · intro k hk hk3 Ωpos rpos φpos
    dsimp only
    intro hAbove hrAbove hOutgoingAbove hIngoing
    let P := Icc a b ×ˢ Icc (0 : ℝ) W
    have hBelowK : IsDoubleNullSolution k Λ N Ωneg rneg φneg := by
      refine ⟨hk,hBelow.2.1,?_,?_,?_,hBelow.2.2.2.2.2⟩
      · exact hBelow.2.2.1.of_le (by exact_mod_cast hk3)
      · exact hBelow.2.2.2.1.of_le (by exact_mod_cast (show k+1 ≤ 3+1 by omega))
      · exact hBelow.2.2.2.2.1.of_le (by exact_mod_cast hk3)
    have hωAbove : ContDiffOn ℝ k (fun p => Real.log (Ωpos p)) P :=
      hAbove.2.2.1.log (fun p hp => (hAbove.2.2.2.2.2.1 p hp).ne')
    have aboveJets {m : ℕ} {F : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
        (hF : ContDiffOn ℝ m F P)
        (hd : ∀ w ∈ Icc 0 W, F (b,w) = d w) :
        ∀ j ≤ m, ((partialV P)^[j] F) (b,0) = iteratedDerivWithin j d (Icc 0 W) 0 := by
      intro j hj
      rw [GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hW) hAbove.2.1
        (right_mem_Icc.mpr hab.le) j (hF.of_le (by exact_mod_cast hj)) 0 ⟨le_rfl,hW.le⟩,
        iteratedDerivWithin_congr hd ⟨le_rfl,hW.le⟩]
    have hφAbove := aboveJets hAbove.2.2.2.2.1 (fun w hw => (hOutgoingAbove w hw).1)
    have hωAboveJets := aboveJets hωAbove (fun w hw => (hOutgoingAbove w hw).2.1)
    have hrAboveJets := aboveJets hAbove.2.2.2.1 (fun w hw => (hOutgoingAbove w hw).2.2)
    let M : Bnc04b.AuxiliaryJetInterface k Λ := {
      a := a, b := b, x0 := 0, J := Icc 0 W, K := Icc lo 0,
      ab := hab, ordJ := ordConnected_Icc, ordK := ordConnected_Icc,
      nontrivJ := ⟨0,⟨le_rfl,hW.le⟩,W,⟨hW.le,le_rfl⟩,hW.ne⟩,
      nontrivK := ⟨lo,⟨le_rfl,hlo.le⟩,0,⟨hlo.le,le_rfl⟩,hlo.ne⟩,
      memJ := ⟨le_rfl,hW.le⟩, memK := ⟨hlo.le,le_rfl⟩,
      left := { Ω2 := Ωpos, r := rpos, φ := φpos, solution := hAbove, radius_pos := hrAbove },
      right := { Ω2 := Ωneg, r := rneg, φ := φneg, solution := hBelowK, radius_pos := hrBelow },
      lapse := fun u hu => (hIngoing u hu).1,
      radius := fun u hu => (hIngoing u hu).2.1,
      scalar := fun u hu => (hIngoing u hu).2.2 }
    have hTransport := ExtOwnerD.p52pJet_determined M
      (fun j hj => (hφAbove j hj).trans (hφ j (hj.trans hk3)).symm)
      (fun j hj => (hωAboveJets j hj).trans (hω j (hj.trans hk3)).symm)
      (by simpa only [iteratedDerivWithin_one,Function.iterate_one] using
        (hrAboveJets 1 (by omega)).trans (hr 1 (by omega)).symm)
    intro u hu
    have ht := hTransport u hu
    exact ⟨ht.2.2,ht.2.1,ht.1⟩

end CriticalCollapse.P66ExtB

module

public import CriticalCollapse.Proofs.ExtOwnerC.FamilyJets
public import CriticalCollapse.Proofs.Data223.Main

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Source main-2026-12-04.tex L1954–1964: the one-sided Taylor
coefficients of the actual background agree with its frozen normal jets
on any positive-width compact past collar. -/
theorem exteriorBackground_jet_on_collar {k n : ℕ} {Λ κ C_H a ε S : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a)
    (_hε : 0 < ε) (hεin : ε < -a) (hS : 0 < S)
    (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k f B.domain)
    (j : ℕ) (hj : j ≤ k) :
    Data223.backgroundJet S ε f j = ((partialV B.domain)^[j] f) (-ε,0) := by
  have ha : a < -ε := by linarith
  have hQ := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (show -S < 0 by linarith))
  exact (Data223.backgroundJet_eq_partialV ha hS hQ (hf.mono hsub) hj).trans
    (normal_subset hsub hQ B.solution.2.1 j (hf.of_le (by exact_mod_cast hj))
      ⟨⟨ha.le,le_rfl⟩,by constructor <;> linarith⟩)

/-- Source main-2026-12-04.tex L1948–1967, actual-family carrier
identification: the prescribed family member is an auxiliary development
of its own outgoing radius trace. The trace has the source regularity,
initial value and initial derivative. No existence, data matching or
bootstrap estimate is assumed beyond the source family carrier. -/
theorem exteriorAuxiliaryFamily_development {k n : ℕ} {Λ κ C_H a ε T S : ℝ}
    (B : ExteriorBackground k n Λ κ C_H a) (F : ExteriorAuxiliaryFamily B T)
    (hε : 0 < ε) (hεin : ε < -a) (hT : 0 < T) (hS : 0 < S)
    (hsub : Icc a (-ε) ×ˢ Icc (-S) 0 ⊆ B.domain) :
    ∃ y : ℝ → ℝ,
      ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) ∧ y 0 = B.radius (-ε,0) ∧
      derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε B.radius 1 ∧
      ∃ m : Data223.AuxiliaryDevelopment k Λ a ε T S B.lapse B.radius B.scalar y,
        m.domain = exteriorAux a ε T ∧ m.lapse = F.lapse ε ∧
        m.radius = F.radius ε ∧ m.scalar = F.scalar ε := by
  have ha : a < -ε := by linarith
  let D := exteriorAux a ε T
  let Q := Icc a (-ε) ×ˢ Icc (-S) 0
  let y := fun V => F.radius ε (-ε,V)
  have hs := F.solution ε hε hεin
  have hleft : ∀ V ∈ Icc 0 T, (-ε,V) ∈ D := fun V hV => ⟨⟨ha.le,le_rfl⟩,hV⟩
  have hy : ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hleft
  have hy0 : y 0 = B.radius (-ε,0) := (F.incoming ε hε hεin (-ε) ⟨ha.le,le_rfl⟩).2.1
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc (by linarith))
  have hj (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (j : ℕ) (hj : j ≤ k) :=
    exteriorBackground_jet_on_collar B hε hεin hS hsub hf j hj
  have hy1 : derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε B.radius 1 := by
    have he := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hs.2.1
      (show -ε ∈ Icc a (-ε) from ⟨ha.le,le_rfl⟩) 1
      (hs.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))) 0 ⟨le_rfl,hT.le⟩
    simp only [Function.iterate_one,iteratedDerivWithin_one] at he
    change derivWithin (fun V => F.radius ε (-ε,V)) (Icc 0 T) 0 = _
    rw [← he]
    change partialV (exteriorAux a ε T) (F.radius ε) (-ε,0) = _
    rw [F.radius_initial_jet ε hε hεin]
    exact (Data223.backgroundJet_eq_partialV ha hS hQ
      (B.solution.2.2.2.1.mono hsub) (by omega : 1 ≤ k+1)).trans
      (normal_subset hsub hQ B.solution.2.1 1
        (B.solution.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega)))
        ⟨⟨ha.le,le_rfl⟩,by constructor <;> linarith⟩) |>.symm
  have hTaylor (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (V : ℝ) :
      Ode.taylorPoly k (Data223.backgroundJet S ε f) V =
        ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] f) (-ε,0) := by
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j hjmem
    rw [hj f hf j (by have := Finset.mem_range.mp hjmem; omega)]
    ring
  have hdata (p : ℝ × ℝ) (hp : p ∈ Geom.dataR a (-ε) 0 T) :
      F.lapse ε p = Real.exp (Data223.auxiliaryDatum k ε S B.lapse B.radius B.scalar y p).2.1 ∧
      F.radius ε p = (Data223.auxiliaryDatum k ε S B.lapse B.radius B.scalar y p).1 ∧
      F.scalar ε p = (Data223.auxiliaryDatum k ε S B.lapse B.radius B.scalar y p).2.2 := by
    obtain ⟨hin,hout⟩ := Data223.auxiliaryDatum_traces (S := S) (k := k)
      (Ω2 := B.lapse) (φ := B.scalar) hy0
    rcases hp with ⟨hu,hV⟩ | ⟨hu,hV⟩
    · have hu' : p.1 = -ε := mem_singleton_iff.mp hu
      rw [show p = (-ε,p.2) from Prod.ext hu' rfl,hout p.2]
      change F.lapse ε (-ε,p.2) = Real.exp (Ode.taylorPoly k _ p.2) ∧
        F.radius ε (-ε,p.2) = y p.2 ∧ F.scalar ε (-ε,p.2) = Ode.taylorPoly k _ p.2
      rw [hTaylor _ (B.solution.2.2.1.log (fun q hq => (B.solution.2.2.2.2.2.1 q hq).ne')),
        hTaylor _ B.solution.2.2.2.2.1]
      refine ⟨?_,rfl,F.outgoing_scalar ε hε hεin p.2 hV⟩
      rw [← F.outgoing_lapse ε hε hεin p.2 hV]
      exact (Real.exp_log (hs.2.2.2.2.2.1 _ (hleft p.2 hV))).symm
    · have hV' : p.2 = 0 := mem_singleton_iff.mp hV
      rw [show p = (p.1,0) from Prod.ext rfl hV',hin p.1]
      obtain ⟨hΩ,hr,hφ⟩ := F.incoming ε hε hεin p.1 hu
      refine ⟨?_,hr,hφ⟩
      change F.lapse ε (p.1,0) = Real.exp (Real.log (B.lapse (p.1,0)))
      rw [Real.exp_log (B.solution.2.2.2.2.2.1 _ (B.cone p.1 ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩))]
      exact hΩ
  let m : Data223.AuxiliaryDevelopment k Λ a ε T S B.lapse B.radius B.scalar y := {
    domain := D, lapse := F.lapse ε, radius := F.radius ε, scalar := F.scalar ε,
    sub := Subset.rfl,
    relativeOpen := ⟨univ,isOpen_univ,by simp [D,exteriorAux,Geom.kR]⟩,
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩,
    contains := by
      intro p hp
      rcases hp with ⟨hu,hV⟩ | ⟨hu,hV⟩
      · exact ⟨by rw [mem_singleton_iff.mp hu]; exact ⟨ha.le,le_rfl⟩,hV⟩
      · exact ⟨hu,by rw [mem_singleton_iff.mp hV]; exact ⟨le_rfl,hT.le⟩⟩,
    solution := hs,
    data := ⟨fun p hp => (hdata p hp).1,fun p hp => (hdata p hp).2.1,
      fun p hp => (hdata p hp).2.2⟩,
    positive := fun p hp _ => F.radius_pos ε hε hεin p hp,
    centre := by intro p hp; exact False.elim hp.2 }
  exact ⟨y,hy,hy0,hy1,m,rfl,rfl,rfl,rfl⟩

end CriticalCollapse.ExtOwnerC

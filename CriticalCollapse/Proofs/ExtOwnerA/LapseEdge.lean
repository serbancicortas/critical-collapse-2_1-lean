module

public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.Bt233.Development
public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4, edge term): the actual
auxiliary outgoing log-lapse jets have the source Taylor increment,
including V=0 and every order i<=k-1. -/
theorem auxiliary_lapse_edge_increment {n k : ℕ} {Λ κ C_H uIn ε T S : ℝ}
    (hε : 0 < ε) (hεin : ε < -uIn) (hε1 : ε ≤ 1)
    (hT : 0 < T) (hT1 : T ≤ 1) (hS : 0 < S) (hCH : 0 ≤ C_H)
    (b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S)
    {y : ℝ → ℝ} (hy0 : y 0 = b.radius (-ε,0))
    (m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y)
    {V : ℝ} (hV : V ∈ Icc 0 T) {i : ℕ} (hi : i ≤ k-1) :
    |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (-ε,V)-
      ((partialV (Icc uIn (-ε) ×ˢ Icc (-S) 0))^[i]
        (fun p => Real.log (b.lapse p))) (-ε,0)| ≤
      ((k+1)*C_H)*V*ε^(((i:ℝ)+1)*(Elem.b0c n^2+1)) := by
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let d := Data223.backgroundJet S ε (fun p => Real.log (b.lapse p))
  have hab : uIn < -ε := by linarith
  have hk := b.solution.1
  have hl := m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  have hedge := fun v hv => ((Bt233.development_traces b.solution hS hy0 m).2 v hv).2.1
  have he : ((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (-ε,V) =
      iteratedDeriv i (Ode.taylorPoly k d) V := by
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) m.solution.2.1
      (fun v hv => show (-ε,v) ∈ m.domain from m.contains (Or.inl ⟨rfl,hv⟩)) i
      (hl.of_le (by exact_mod_cast (show i ≤ k by omega))) V hV]
    rw [iteratedDerivWithin_congr hedge hV,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        ((Ode.contDiff_taylorPoly k d).of_le (by simp)).contDiffAt hV]
  have hd (j : ℕ) (hj : j ≤ k) : d j =
      ((partialV B)^[j] (fun p => Real.log (b.lapse p))) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1
      (b.solution.2.2.1.log (fun p hp => (b.solution.2.2.2.2.2.1 p hp).ne')) hj
  have hcoef : ∀ j : ℕ, 1 ≤ j → j ≤ k → |d j| ≤ C_H*ε^((j:ℝ)*(Elem.b0c n^2+1)) := by
    intro j hj hjk
    rw [hd j hjk]
    simpa only [abs_neg,abs_of_pos hε] using b.logLapseJets (-ε) ⟨hab.le,le_rfl⟩ j hj hjk
  rw [he,← hd i (by omega),← P52gData.iteratedTaylor_at_zero k d (by omega)]
  have hh := P52gData.iteratedTaylor_increment_bound k d (m := i) hε hε1
    (by positivity : 0 ≤ Elem.b0c n^2+1) hCH hcoef ⟨hV.1,hV.2.trans hT1⟩
  nlinarith

end CriticalCollapse.ExtOwnerA

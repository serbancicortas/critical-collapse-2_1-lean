module

public import CriticalCollapse.Proofs.GtChain176.Mixed

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 Loc4b

/-- Graph node C3-UPG(iv), full top sup from the wave equation
(619–622): the two pure top sup estimates and
lower forcing jets control every ordered top derivative. This
replaces compactness of the high jet box by an explicit affine cap.
All equations and derivatives are on the original closed domain. -/
theorem c3Upg_full_jets_of_pure {Q : Set (ℝ × ℝ)} {n : ℕ} {f H : ℝ × ℝ → ℝ}
    {K B S : ℝ} (hQ : UniqueDiffOn ℝ Q) (hint : Q ⊆ closure (interior Q))
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (cf : ContDiffOn ℝ n f Q) (bf : JetDist (n-1) Q f (fun _ => 0) K)
    (hm : EqOn (partialU Q (partialV Q f)) H Q)
    (bH : JetDist (n-2) Q H (fun _ => 0) B)
    (hU : ∀ p ∈ Q, |((partialU Q)^[n] f) p| ≤ S)
    (hV : ∀ p ∈ Q, |((partialV Q)^[n] f) p| ≤ S) :
    JetDist n Q f (fun _ => 0) (K+B+S) := by
  apply gt22_jetDist_of_words n
  intro w hw p hp
  by_cases hl : w.length ≤ n-1
  · exact (gt22_words_of_jetDist w bf hl p hp).trans (by linarith)
  have hn : w.length = n := by omega
  have hc := word_counts w
  by_cases hu : 0 < w.count true
  · by_cases hv : 0 < w.count false
    · let v := List.replicate (w.count true-1) true ++ List.replicate (w.count false-1) false
      have hvlen : v.length ≤ n-2 := by simp only [v,List.length_append,List.length_replicate]; omega
      have hvword : wordPartial Q v H =
          ((partialU Q)^[w.count true-1] ((partialV Q)^[w.count false-1] H)) := by
        simp only [v,gt22_word_append,gt22_word_replicate,pd,ite_true,Bool.false_eq_true,ite_false]
      rw [(formal_word_relation hQ hint cf hm w hu hv hw) hp,← hvword]
      exact (gt22_words_of_jetDist v bH hvlen p hp).trans (by linarith)
    · have hv0 : w.count false=0 := by omega
      have hun : w.count true=n := by omega
      have he := (wordPartial_eq_canonical hQ hint w cf hw) hp
      simp only [hv0,hun,Function.iterate_zero_apply] at he
      rw [he]
      exact (hU p hp).trans (by linarith)
  · have hu0 : w.count true=0 := by omega
    have hvn : w.count false=n := by omega
    have he := (wordPartial_eq_canonical hQ hint w cf hw) hp
    simp only [hu0,hvn,Function.iterate_zero_apply] at he
    rw [he]
    exact (hV p hp).trans (by linarith)

end CriticalCollapse.Upg277

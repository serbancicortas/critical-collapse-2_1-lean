module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.GtChain176.Coordinates

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 Loc4b GtChain176

/-- Graph node C3-UPG(iv), low jet bookkeeping (619–622): an existing lower jet cap and the actual next-order
word bounds give the full next jet cap on the same closed domain. -/
theorem jetDist_succ_of_top {n : ℕ} {Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hlow : JetDist n Q f (fun _ => 0) B)
    (htop : ∀ d : Fin (n+1) → Bool, ∀ p ∈ Q,
      |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B) :
    JetDist (n+1) Q f (fun _ => 0) B := by
  apply gt22_jetDist_of_words
  intro w hw p hp
  by_cases hlo : w.length ≤ n
  · exact gt22_words_of_jetDist w hlow hlo p hp
  · have he : w.length=n+1 := by omega
    have hh : ∀ m : ℕ, m=n+1 → ∀ d : Fin m → Bool, ∀ p ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) f) p| ≤ B := by
      intro m hm
      subst m
      exact htop
    simpa only [List.ofFn_get,c3Hol_foldr_word] using hh w.length he w.get p hp

end CriticalCollapse.Upg277

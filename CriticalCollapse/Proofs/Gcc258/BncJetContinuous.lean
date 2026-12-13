module

public import CriticalCollapse.Proofs.Gcc258.BncStripContinuous

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b

/-- Graph node BNC09-01S(b), jet regularity:
an ordered n-jet of a classical C^(n+1) field is classically C1 on the
same closed domain, using only within-domain derivatives. -/
theorem bnc0901S_wordC1 {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n+1 : ℕ) f D)
    (d : Fin n → Bool) :
    ContDiffOn ℝ 1 ((List.ofFn d).foldr (fun j g => pd D j g) f) D := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [GC3.foldr_ofFn_succ]
    exact ih (GC3.pd_contDiffOn hu hf _) _

/-- Graph node BNC09-01S(b), strip assembly:
compatible local Sigma jets with the proved top-derivative controls glue
to a continuous strip jet, with the source horizontal Lipschitz constant
on the entire closed strip, including rho=delta_L/2. -/
theorem bnc0901S_glueJet {lo hi δ B K : ℝ} (hδ : 0 < δ)
    (hwidth : δ ≤ hi-lo) (hB : 0 ≤ B) (hK : 0 ≤ K)
    {n : ℕ} {f : ℝ → ℝ × ℝ → ℝ}
    (hreg : ∀ a, lo ≤ a → a+δ ≤ hi → ContDiffOn ℝ (n+1 : ℕ) (f a) (deltaJ a δ))
    (hag : ∀ a b, lo ≤ a → a+δ ≤ hi → lo ≤ b → b+δ ≤ hi →
      ∀ s w, 0 < w → deltaJ s w ⊆ deltaJ a δ → deltaJ s w ⊆ deltaJ b δ →
        EqOn (f a) (f b) (deltaJ s w))
    (d : Fin n → Bool)
    (hrad : ∀ a, lo ≤ a → a+δ ≤ hi → ∀ p ∈ deltaJ a δ,
      |partialU (deltaJ a δ)
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) p| ≤ B)
    (hhor : ∀ a, lo ≤ a → a+δ ≤ hi → ∀ ρ s t,
      (ρ,s) ∈ deltaJ a δ → (ρ,t) ∈ deltaJ a δ →
      |((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) (ρ,t)-
        ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) (ρ,s)| ≤ K*|t-s|) :
    ContinuousOn (bncStripJet hi δ f d) (bncStrip lo hi δ) ∧
      ∀ ρ ∈ Icc 0 (δ/2), ∀ s ∈ Icc (lo+ρ) (hi-ρ), ∀ t ∈ Icc (lo+ρ) (hi-ρ),
        |bncStripJet hi δ f d (ρ,t)-bncStripJet hi δ f d (ρ,s)| ≤ K*|t-s| := by
  have hr : ∀ a, lo ≤ a → a+δ ≤ hi → ContDiffOn ℝ n (f a) (deltaJ a δ) :=
    fun a ha hb => (hreg a ha hb).of_le (by norm_cast; omega)
  have he (a : ℝ) (ha : lo ≤ a) (hb : a+δ ≤ hi) :=
    bnc0901S_stripJet_eq hδ hwidth hr hag ha hb d
  apply bnc0901S_stripContinuous hδ hwidth hB hK
  · intro t ρ σ hρ hσ
    let r := max ρ σ
    have hm : (r,t) ∈ bncStrip lo hi δ := by
      rcases le_total ρ σ with h | h
      · simpa only [r,max_eq_right h] using hσ
      · simpa only [r,max_eq_left h] using hρ
    obtain ⟨ha,hb,hp⟩ := bnc0901S_cover hwidth hm
    let a := min (t-r) (hi-δ)
    have hρr : ρ ≤ r := le_max_left _ _
    have hσr : σ ≤ r := le_max_right _ _
    have hpρ : (ρ,t) ∈ deltaJ a δ :=
      ⟨hρ.1,hρ.2.1,by dsimp [a] at *; linarith [hp.2.2.1],
        by dsimp [a] at *; linarith [hp.2.2.2]⟩
    have hpσ : (σ,t) ∈ deltaJ a δ :=
      ⟨hσ.1,hσ.2.1,by dsimp [a] at *; linarith [hp.2.2.1],
        by dsimp [a] at *; linarith [hp.2.2.2]⟩
    rw [he a ha hb hpρ,he a ha hb hpσ]
    exact bnc0901S_radialSegment
      (bnc0901S_wordC1 (uniqueDiffOn_deltaJ a hδ) n (hreg a ha hb) d)
      hpρ hpσ (hrad a ha hb)
  · intro ρ hρ a ha hb s t hs ht
    rw [he a ha hb hs,he a ha hb ht]
    simpa only [abs_sub_comm,abs_sub_comm t s] using hhor a ha hb ρ s t hs ht

end CriticalCollapse.Gcc258

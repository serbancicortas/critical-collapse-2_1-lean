module

public import CriticalCollapse.Proofs.RrChainB.EnergyFiniteness
public import CriticalCollapse.Proofs.RrChainB.TruncatedSlicing

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4, Closing): the actual
bounded normalized-energy set supplies its supremum and the absorption
inequality. No separate nonnegative-M or supremum-inequality premise is
needed. The pointwise source energy step is still an analytic input to
this closure lemma, and its uniform constants do not involve Taylor K. -/
theorem rr63Dc2I2_supremumClosure {α : Type*} {S : Set α} {E W : α → ℝ}
    {eps C k : ℝ} (he : 0 < eps) (hW : ∀ p ∈ S, 0 < W p)
    (hE : ∀ p ∈ S, 0 ≤ E p)
    (hbounded : BddAbove ((fun p => E p/(eps^2*W p)) '' S))
    (hk : k ≤ 1/2)
    (hstep : ∀ p ∈ S,
      E p ≤ (C+k*sSup ((fun q => E q/(eps^2*W q)) '' S))*eps^2*W p) :
    ∀ p ∈ S, E p ≤ 2*C*eps^2*W p := by
  by_cases hne : S.Nonempty
  · let A := (fun p => E p/(eps^2*W p)) '' S
    let M := sSup A
    obtain ⟨p0,hp0⟩ := hne
    have hM : 0 ≤ M :=
      (div_nonneg (hE p0 hp0) (mul_nonneg (sq_nonneg eps) (hW p0 hp0).le)).trans
        (le_csSup hbounded (mem_image_of_mem _ hp0))
    have hineq : M ≤ C+k*M := by
      apply csSup_le ⟨_,mem_image_of_mem _ hp0⟩
      rintro _ ⟨p,hp,rfl⟩
      apply (div_le_iff₀ (mul_pos (sq_pos_of_pos he) (hW p hp))).2
      have H := hstep p hp
      change E p ≤ (C+k*M)*eps^2*W p at H
      nlinarith only [H]
    have hMbound := Rrx294.strip2_absorbFinite hM hk hineq
    intro p hp
    have H := (div_le_iff₀ (mul_pos (sq_pos_of_pos he) (hW p hp))).mp
      ((le_csSup hbounded (mem_image_of_mem _ hp)).trans hMbound)
    nlinarith only [H]
  · intro p hp
    exact (hne ⟨p,hp⟩).elim

end CriticalCollapse.RrChainB

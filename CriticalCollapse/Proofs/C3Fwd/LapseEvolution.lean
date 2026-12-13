module

public import CriticalCollapse.Proofs.C3Fwd.DifferenceTransport
public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, top-lapse evolution from the original PDE
(P52-GAPS L229–237): the highest tangential derivative of the log-lapse
jet is supplied by the two field equations at classical order n+1.
No extra derivative of the fields or commuted equation is assumed.
The full source difference can be bounded by LapseSource.lean; the
outgoing edge retains its required absence of a V factor. -/
theorem p53gDho_lapse_from_equations {n : ℕ} {Λ a u ε T V A B χ q η : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hεa : ε < -a) (hT : 0 < T) (hT1 : T ≤ 1)
    (hu : u ∈ Icc a (-ε)) (hu1 : |u| ≤ 1) (hV : V ∈ Icc 0 T)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : 0 ≤ q-χ) (hp : 1 ≤ q+η) (hη : 0 ≤ η+χ)
    (hδ : IsDoubleNullSolution (n+1) Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hεsol : IsDoubleNullSolution (n+1) Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p)
    (hsource : ∀ s ∈ Icc u (-ε),
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n]
          (Ode4.bn08LogSource Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ φδ)) (s,V)-
        ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n]
          (Ode4.bn08LogSource Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε φε)) (s,V)| ≤
        A*ε^χ*V*|s|^(q+η-1))
    (hedge : |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1]
      (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (-ε,V)| ≤ B*ε^q) :
    |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[n+1]
      (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤
      (A+B)*ε^χ*|u|^(q-χ) := by
  let I := Icc a (-ε)
  let J := Icc 0 T
  let D := I ×ˢ J
  let g := fun s => ((partialV D)^[n+1]
    (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (s,V)
  let dg := fun s =>
    ((partialV D)^[n] (Ode4.bn08LogSource Λ D Ωδ φδ)) (s,V)-
      ((partialV D)^[n] (Ode4.bn08LogSource Λ D Ωε φε)) (s,V)
  have hab : a < -ε := by linarith
  have hIn : I.Nontrivial := ⟨a,left_mem_Icc.mpr hab.le,-ε,right_mem_Icc.mpr hab.le,hab.ne⟩
  have hJn : J.Nontrivial := ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩
  have htopδ := (Bnc04b.auxiliaryVanishingJets_transverseDerivatives
    ordConnected_Icc ordConnected_Icc hIn hJn hδ hrδ).1
  have htopε := (Bnc04b.auxiliaryVanishingJets_transverseDerivatives
    ordConnected_Icc ordConnected_Icc hIn hJn hεsol hrε).1
  have hld : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ωδ p)) D :=
    hδ.2.2.1.log (fun p hp => (hδ.2.2.2.2.2.1 p hp).ne')
  have hle : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ωε p)) D :=
    hεsol.2.2.1.log (fun p hp => (hεsol.2.2.2.2.2.1 p hp).ne')
  have hsub : Icc u (-ε) ⊆ I := Icc_subset_Icc hu.1 le_rfl
  have he : ∀ s ∈ Icc u (-ε), g s=
      ((partialV D)^[n+1] (fun p => Real.log (Ωδ p))) (s,V)-
        ((partialV D)^[n+1] (fun p => Real.log (Ωε p))) (s,V) := by
    intro s hs
    exact Cm232.normal_sub hδ.2.1 (n+1) hld hle (x := (s,V)) ⟨hsub hs,hV⟩
  have hg : ∀ s ∈ Icc u (-ε), HasDerivWithinAt g (dg s) (Icc u (-ε)) s := by
    intro s hs
    have hd := ((htopδ n le_rfl (s,V) ⟨hsub hs,hV⟩).2.sub
      (htopε n le_rfl (s,V) ⟨hsub hs,hV⟩).2).mono hsub
    exact hd.congr (fun t ht => he t ht) (he s hs)
  exact p53gDho_lapse_transport hε hu.2 hu1 hA hB ⟨hV.1,hV.2.trans hT1⟩
    hq hp hη hg hsource hedge

end CriticalCollapse.C3Fwd

module

public import CriticalCollapse.Proofs.C3Fwd.DifferenceTransport
public import CriticalCollapse.Proofs.Pa236.Mixed

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, D1 on the actual common domain
(P52-GAPS L196–197): the frozen normal jet is differentiated on the
closed vertical slice, so A1d and the vanishing incoming jet give the
quadratic V gain with coefficient one. No slice-derivative identity is
added as a premise. -/
theorem p53gDpre_radius_from_bootstrap {k : ℕ} {D : Set (ℝ × ℝ)}
    {R : ℝ × ℝ → ℝ} {u T ε χ w η : ℝ}
    (hD : UniqueDiffOn ℝ D) (hε : 0 < ε)
    (hR : ContDiffOn ℝ (k+1:ℕ) R D)
    (htrace : ∀ V ∈ Icc 0 T, (u,V) ∈ D)
    (hzero : ∀ j ≤ k, ((partialV D)^[j] R) (u,0)=0)
    (hA1 : ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η)) :
    ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] R) (u,V)| ≤ ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η) := by
  intro V hV i hi
  have hjet : ContDiffOn ℝ 1 ((partialV D)^[i] R) D :=
    Calc.contDiffOn_iterate_partialV hD i 1 (hR.of_le (by norm_cast; omega))
  have hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => ((partialV D)^[i] R) (u,t))
        (((partialV D)^[i+1] R) (u,t)) (Icc 0 T) t := by
    intro t ht
    have hh := (hjet.differentiableOn one_ne_zero (u,t) (htrace t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t ((hasDerivWithinAt_const t (Icc 0 T) u).prodMk (hasDerivWithinAt_id t (Icc 0 T))) htrace
    simp only [Function.comp_def] at hh
    convert hh using 1
    change ((partialV D)^[i+1] R) (u,t)=partialV D (((partialV D)^[i]) R) (u,t)
    rw [Function.iterate_succ_apply']
  have hh := p53gDpre_quadratic_increment
    (A := ε^χ*|u|^(((i:ℝ)+1)*w+1+η)) (by positivity) hV hd (hzero i (by omega))
    (fun t ht => by
      convert hA1 t ht i hi using 1
      ring)
  convert hh using 1; ring

/-- Graph node P53G-DPRE, D3 differential step (P52-GAPS L199):
commute the original radius difference equation on its closed domain,
then integrate its linearly vanishing forcing in V. All frozen mixed
and normal derivatives are connected to their classical slice derivatives
inside the proof. The forcing estimate is an analytic intermediate. -/
theorem p53gDpre_mixed_radius_from_equation {k : ℕ} {D : Set (ℝ × ℝ)}
    {R F : ℝ × ℝ → ℝ} {u T A : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hT : 0 < T) (hA : 0 ≤ A)
    (hR : ContDiffOn ℝ (k+1:ℕ) R D)
    (htrace : ∀ V ∈ Icc 0 T, (u,V) ∈ D)
    (heq : EqOn (partialV D (partialU D R)) F D)
    (hzero : ∀ i : ℕ, i+1 ≤ k → partialU D (((partialV D)^[i]) R) (u,0)=0)
    (hbound : ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] F) (u,V)| ≤ A*V) :
    ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D (((partialV D)^[i]) R) (u,V)| ≤ A*V^2 := by
  intro V hV i hi
  have huReg : ContDiffOn ℝ k (partialU D R) D := Calc.contDiffOn_partialU hD hR
  have hjet : ContDiffOn ℝ 1 ((partialV D)^[i] (partialU D R)) D :=
    Calc.contDiffOn_iterate_partialV hD i 1 (huReg.of_le (by norm_cast; omega))
  have hcomm := Calc.iterate_partialV_partialU_comm hD hcl i
    (hR.of_le (by norm_cast; omega))
  have hd : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun t => ((partialV D)^[i] (partialU D R)) (u,t))
        (((partialV D)^[i] F) (u,t)) (Icc 0 T) t := by
    intro t ht
    have hh := (hjet.differentiableOn one_ne_zero (u,t) (htrace t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t ((hasDerivWithinAt_const t (Icc 0 T) u).prodMk (hasDerivWithinAt_id t (Icc 0 T))) htrace
    simp only [Function.comp_def] at hh
    convert hh using 1
    change ((partialV D)^[i] F) (u,t)=partialV D (((partialV D)^[i]) (partialU D R)) (u,t)
    rw [← Function.iterate_succ_apply' (partialV D) i (partialU D R),
      Function.iterate_succ_apply,Calc.iterate_partialV_congr i heq (htrace t ht)]
  have hz : ((partialV D)^[i] (partialU D R)) (u,0)=0 := by
    rw [hcomm (htrace 0 ⟨le_rfl,hT.le⟩)]
    exact hzero i hi
  have hh := p53gDpre_quadratic_increment hA hV hd hz (fun t ht => hbound t ht i hi)
  rwa [hcomm (htrace V hV)] at hh

end CriticalCollapse.C3Fwd

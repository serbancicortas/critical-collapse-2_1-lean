module

public import CriticalCollapse.Proofs.P66ExtA.ConeTransfer
public import CriticalCollapse.Proofs.P66ExtA.Corner
public import CriticalCollapse.Proofs.ExtOwnerD.DomainCoefficients
public import CriticalCollapse.Proofs.C3xCont212.Collar

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
open scoped ContDiff
set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §§1.3,2.0; TeX L2795–2802): attaining the complete
outgoing cone datum supplies all four outgoing P52P conditions on an
arbitrary relatively open development, before full-width existence.
The wave equation proves differentiability of every Taylor coefficient;
no extra top tangential regularity or corner-jet premise is assumed.
All derivatives use the actual development domain and closed data edge. -/
theorem outgoingBootstrapRows_of_coneData
    {Λ q CL κ K CE a b W : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hdata : RectangleData 2 a b 0 W XB XL)
    (d : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2))
    (hConeData :
      let I := Icc (0 : ℝ) W
      let rL := fun w => (XL w).1
      let ωL := fun w => (XL w).2.1
      let φL := fun w => (XL w).2.2
      let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL I 0)
      ContDiffOn ℝ 3 φL I ∧ ContDiffOn ℝ 3 ωL I ∧ ContDiffOn ℝ 4 rL I ∧
      ∀ w ∈ I,
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL I w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL I w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL I w| ≤ CL*|b|^((j : ℝ)*(q+1)+1)) ∧
        (κ/4)/K*|b|^((q+1)+1) ≤ derivWithin rL I w ∧
        derivWithin rL I w ≤ K*CE*|b|^((q+1)+1) ∧
        iteratedDerivWithin 2 rL I w =
          derivWithin ωL I w*derivWithin rL I w-rL w*(derivWithin φL I w)^2 ∧
        (|ψ w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
          |derivWithin ψ I w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
          |iteratedDerivWithin 2 ψ I w| ≤ CL*w*|b|^(3*(q+1))) ∧
        (∀ j ≤ 1,
          |iteratedDerivWithin j ωL I w-iteratedDerivWithin j ωL I 0| ≤
            CL*w*|b|^(((j : ℝ)+1)*(q+1))) ∧
        (∀ i ≤ 1,
          |iteratedDerivWithin (i+1) rL I w-iteratedDerivWithin (i+1) rL I 0| ≤
            CL*w*|b|^(((i : ℝ)+2)*(q+1)+1)) ) :
    let D := d.domain
    let c := fun j u => ((partialV D)^[j] d.scalar) (u,0)
    let ψ := fun p => d.scalar p-Ren227.taylorVPart 2 c 0 p
    (∀ V ∈ Icc 0 W, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ψ) (b,V)| ≤ CL*V^(2+1-j)*|b|^(((2:ℝ)+1)*(q+1))) ∧
    (∀ V ∈ Icc 0 W, ∀ i ≤ 2-1,
      |((partialV D)^[i] (fun p => Real.log (d.lapse p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (d.lapse p))) (b,0)| ≤ CL*V*|b|^(((i:ℝ)+1)*(q+1))) ∧
    (∀ V ∈ Icc 0 W, ∀ i ≤ 2-1,
      |((partialV D)^[i+1] d.radius) (b,V)-((partialV D)^[i+1] d.radius) (b,0)| ≤
        CL*V*|b|^(((i:ℝ)+2)*(q+1)+1)) ∧
    (∀ V ∈ Icc 0 W, |((partialV D)^[2] (fun p => Real.log (d.lapse p))) (b,V)| ≤ CL*|b|^((2:ℝ)*(q+1))) := by
  let S := Icc (0 : ℝ) W
  let φL := fun V => (XL V).2.2
  let ωL := fun V => (XL V).2.1
  let rL := fun V => (XL V).1
  let c := fun j u => ((partialV d.domain)^[j] d.scalar) (u,0)
  let poly := Ode.taylorPoly 2 (fun i => c i b)
  let rem := exteriorPsi φL (fun i => iteratedDerivWithin i φL S 0)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hdata.xi_lt
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl,hdata.xi_lt.le⟩
  have hleft : ∀ V ∈ S, (b,V) ∈ d.domain :=
    fun V hV => d.contains (Or.inl ⟨rfl,hV⟩)
  have hbottom : ∀ u ∈ Icc a b, (u,0) ∈ d.domain :=
    fun u hu => d.contains (Or.inr ⟨hu,rfl⟩)
  have hφdata : EqOn (fun V => d.scalar (b,V)) φL S := by
    intro V hV
    simpa [rectangleDatum,φL] using d.data.2.2 (show (b,V) ∈ dataR a b 0 W from Or.inl ⟨rfl,hV⟩)
  have hrdata : EqOn (fun V => d.radius (b,V)) rL S := by
    intro V hV
    simpa [rectangleDatum,rL] using d.data.2.1 (show (b,V) ∈ dataR a b 0 W from Or.inl ⟨rfl,hV⟩)
  have hωdata : EqOn (fun V => Real.log (d.lapse (b,V))) ωL S := by
    intro V hV
    have hh : d.lapse (b,V) = Real.exp (ωL V) := by
      simpa [rectangleDatum,ωL] using d.data.1 (show (b,V) ∈ dataR a b 0 W from Or.inl ⟨rfl,hV⟩)
    change Real.log (d.lapse (b,V)) = ωL V
    rw [hh,Real.log_exp]
  have hωreg : ContDiffOn ℝ 2 (fun p => Real.log (d.lapse p)) d.domain :=
    d.solution.2.2.1.log (fun p hp => (d.solution.2.2.2.2.2.1 p hp).ne')
  have hφtrace (j : ℕ) (hj : j ≤ 2) (V : ℝ) (hV : V ∈ S) :
      ((partialV d.domain)^[j] d.scalar) (b,V) = iteratedDerivWithin j φL S V := by
    rw [Bt233.iterate_partialV_trace hS d.solution.2.1 hleft j
      (d.solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) V hV,
      iteratedDerivWithin_congr hφdata hV]
  have hωtrace (j : ℕ) (hj : j ≤ 2) (V : ℝ) (hV : V ∈ S) :
      ((partialV d.domain)^[j] (fun p => Real.log (d.lapse p))) (b,V) =
        iteratedDerivWithin j ωL S V := by
    rw [Bt233.iterate_partialV_trace hS d.solution.2.1 hleft j
      (hωreg.of_le (by exact_mod_cast hj)) V hV,iteratedDerivWithin_congr hωdata hV]
  have hrtrace (j : ℕ) (hj : j ≤ 3) (V : ℝ) (hV : V ∈ S) :
      ((partialV d.domain)^[j] d.radius) (b,V) = iteratedDerivWithin j rL S V := by
    rw [Bt233.iterate_partialV_trace hS d.solution.2.1 hleft j
      (d.solution.2.2.2.1.of_le (by exact_mod_cast hj)) V hV,
      iteratedDerivWithin_congr hrdata hV]
  have hc : ∀ j ≤ 2, DifferentiableOn ℝ (c j) (Icc a b) :=
    ExtOwnerD.domain_scalar_coefficients_differentiable hdata.u_lt hdata.xi_lt
      d.relativeOpen hbottom d.solution (fun p hp => d.positive p hp (by simp))
  have hcoeff (j : ℕ) (hj : j ≤ 2) : c j b = iteratedDerivWithin j φL S 0 :=
    hφtrace j hj 0 h0
  have hpoly : ContDiff ℝ ∞ poly := Ode.contDiff_taylorPoly 2 _
  have hrem : rem = φL - poly := by
    funext V
    dsimp only [rem,poly]
    rw [exteriorPsi_eq_sum]
    unfold Ode.taylorPoly
    dsimp only [Pi.sub_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoeff i (by have hh := Finset.mem_range.mp hi; omega)]
    ring
  have hφL : ContDiffOn ℝ 3 φL S := hConeData.1
  have hremJets (j : ℕ) (hj : j ≤ 2) (V : ℝ) (hV : V ∈ S) :
      ((partialV d.domain)^[j]
        (fun p => d.scalar p-Ren227.taylorVPart 2 c 0 p)) (b,V) =
      iteratedDerivWithin j rem S V := by
    have he := Ren227.iterate_partialV_sub_taylor
      (fun p hp => ⟨(d.sub hp).1,mem_univ p.2⟩) d.solution.2.1
      d.solution.2.2.2.2.1 c hc hj (hleft V hV)
    rw [he]
    dsimp only
    rw [hφtrace j hj V hV,hrem]
    rw [iteratedDerivWithin_sub hV hS (hφL.of_le (by exact_mod_cast (hj.trans (by omega)) ) V hV)
      ((hpoly.of_le (by simp)).contDiffAt.contDiffWithinAt)]
    rw [iteratedDerivWithin_eq_iteratedDeriv hS
      ((hpoly.of_le (by simp)).contDiffAt) hV]
    rw [Ren227.taylorVPart_eq]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro V hV j hj1 hj2
    rw [hremJets j hj2 V hV]
    obtain ⟨_,_,_,_,_,_,hR,_,_⟩ := hConeData.2.2.2 V hV
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · simpa [iteratedDerivWithin_one,mul_assoc,rem,S,φL,show (2:ℝ)+1=3 by norm_num] using hR.2.1
    · simpa [mul_assoc,rem,S,φL,show (2:ℝ)+1=3 by norm_num] using hR.2.2
  · intro V hV i hi
    rw [hωtrace i (by omega) V hV,hωtrace i (by omega) 0 h0]
    obtain ⟨_,_,_,_,_,_,_,hI,_⟩ := hConeData.2.2.2 V hV
    exact hI i (by omega)
  · intro V hV i hi
    rw [hrtrace (i+1) (by omega) V hV,hrtrace (i+1) (by omega) 0 h0]
    obtain ⟨_,_,_,_,_,_,_,_,hI⟩ := hConeData.2.2.2 V hV
    exact hI i (by omega)
  · intro V hV
    rw [hωtrace 2 (by omega) V hV]
    exact (hConeData.2.2.2 V hV).2.1 2 ⟨by omega,by omega⟩

end CriticalCollapse.P66ExtA

module

public import CriticalCollapse.Proofs.RrChainE.BondiTransport

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4): the outgoing chart
factor depends only on the outgoing coordinate, hence has zero incoming
derivative within the actual domain, also on its closed boundary. -/
theorem rr64c1_chartFactor {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {mu : ℝ → ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (hmu : DifferentiableWithinAt ℝ mu (Prod.snd '' D) p.2) :
    DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => mu q.2) D p ∧
      partialU D (fun q => mu q.2) p = 0 := by
  have hd := hmu.hasFDerivWithinAt.comp p hasFDerivWithinAt_snd
    (fun q hq => mem_image_of_mem Prod.snd hq)
  simp only [Function.comp_def] at hd
  refine ⟨hd.differentiableWithinAt, ?_⟩
  unfold partialU
  rw [hd.fderivWithin hD]
  simp

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, TP/TQ): subtraction
of the two source wave equations retains the inverse chart factor in TQ.
These are exact algebraic identities, before any estimates are taken. -/
theorem rr64c1_transportAlgebra {a b aE bE p q pE qE m mE mu eps : ℝ}
    (hmu : mu ≠ 0) (h : 2*m+a*p+b*q = 0) (hE : 2*mE+aE*pE+bE*qE = 0) :
    2*(mu*mE-(1-eps)*m)+aE*(mu*pE-(1-eps)*p) =
      -mu*bE*(qE-(1-eps)*q)-
        (1-eps)*((aE-a)*p+(mu*bE-b)*q) ∧
    2*(mE-(1-eps)*m)+bE*(qE-(1-eps)*q) =
      -aE*mu⁻¹*(mu*pE-(1-eps)*p)-
        (1-eps)*((aE*mu⁻¹-a)*p+(bE-b)*q) := by
  constructor
  · linear_combination mu*hE-(1-eps)*h
  · field_simp
    linear_combination mu*hE-(1-eps)*mu*h

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, TP/TQ): both transport
identities for the actual frozen solution fields in the common outgoing
chart. The source factor mu is the ratio of outgoing derivatives; no
transport identity is added as an assumption. The closed-domain Schwarz
condition is retained for the incoming jet in TQ. -/
theorem rr64c1_sourceTransports {D : Set (ℝ × ℝ)} {Λ eps : ℝ}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {mu : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D O r phi)
    (hsolE : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {z : ℝ × ℝ} (hz : z ∈ D) (hzi : z ∈ closure (interior D))
    (hr : r z ≠ 0) (hrE : rE z ≠ 0) (hmu0 : mu z.2 ≠ 0)
    (hmu : DifferentiableWithinAt ℝ mu (Prod.snd '' D) z.2) :
    let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
    let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
    let a := partialU D r z/r z
    let b := partialV D r z/r z
    let aE := partialU D rE z/rE z
    let bE := partialV D rE z/rE z
    2*partialU D P z+aE*P z =
      -mu z.2*bE*Q z-(1-eps)*((aE-a)*partialV D phi z+
        (mu z.2*bE-b)*partialU D phi z) ∧
    2*partialV D Q z+bE*Q z =
      -aE*(mu z.2)⁻¹*P z-(1-eps)*
        ((aE*(mu z.2)⁻¹-a)*partialV D phi z+(bE-b)*partialU D phi z) := by
  let P := fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q
  let Q := fun q => partialU D phiE q-(1-eps)*partialU D phi q
  have hD := hsol.2.1
  have hf : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hfE : ContDiffOn ℝ 2 phiE D := hsolE.2.2.2.2.1.of_le (by norm_num)
  have dfU := differentiableWithinAt_partialU hf hD hz
  have dfV := differentiableWithinAt_partialV hf hD hz
  have dfEU := differentiableWithinAt_partialU hfE hD hz
  have dfEV := differentiableWithinAt_partialV hfE hD hz
  obtain ⟨dmu,hmuU⟩ := rr64c1_chartFactor (hD z hz) hmu
  have hP : partialU D P z = mu z.2*partialU D (partialV D phiE) z-
      (1-eps)*partialU D (partialV D phi) z := by
    dsimp only [P]
    rw [partialU_sub (f := fun q => mu q.2*partialV D phiE q) (hD z hz)
      (dmu.fun_mul dfEV) (dfV.const_mul (1-eps)),
      partialU_mul (hD z hz) dmu dfEV,hmuU,zero_mul,zero_add,
      GT03.partialU_const_mul (1-eps) (hD z hz) dfV]
  have hQ : partialV D Q z = partialU D (partialV D phiE) z-
      (1-eps)*partialU D (partialV D phi) z := by
    dsimp only [Q]
    rw [partialV_sub (hD z hz) dfEU (dfU.const_mul (1-eps)),
      GT03.partialV_const_mul (1-eps) (hD z hz) dfU,
      ← partialU_partialV_comm hfE hD hz hzi,
      ← partialU_partialV_comm hf hD hz hzi]
  have hw : 2*partialU D (partialV D phi) z+
      (partialU D r z/r z)*partialV D phi z+
      (partialV D r z/r z)*partialU D phi z = 0 := by
    have H := (hsol.2.2.2.2.2.2 z hz).1
    field_simp
    linarith only [H]
  have hwE : 2*partialU D (partialV D phiE) z+
      (partialU D rE z/rE z)*partialV D phiE z+
      (partialV D rE z/rE z)*partialU D phiE z = 0 := by
    have H := (hsolE.2.2.2.2.2.2 z hz).1
    field_simp
    linarith only [H]
  have H := rr64c1_transportAlgebra (eps := eps) hmu0 hw hwE
  dsimp only
  rw [show (fun q => mu q.2*partialV D phiE q-(1-eps)*partialV D phi q) = P from rfl,
    show (fun q => partialU D phiE q-(1-eps)*partialU D phi q) = Q from rfl,hP,hQ]
  exact H

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4, E1/E2 densities):
the exact two transport equations imply the good-sign energy densities.
The reciprocal outgoing chart factor is already retained in the TQ input
through H. This is the algebra used after sourceTransports. -/
theorem rr64c1_energyDensities {P Q PU QV aE bE G H U w : ℝ}
    (hTP : 2*PU+aE*P = -bE*Q+G) (hTQ : 2*QV+bE*Q = H)
    (hbE : 0 ≤ bE) (hw : 0 ≤ w) :
    2*P*PU = U⁻¹*P^2+(-aE-U⁻¹)*P^2-bE*P*Q+G*P ∧
    2*w*Q*QV = -bE*w*Q^2+w*Q*H ∧
    2*w*Q*QV ≤ w*|Q| *|H| := by
  have h1 : 2*P*PU = U⁻¹*P^2+(-aE-U⁻¹)*P^2-bE*P*Q+G*P := by
    linear_combination P*hTP
  have h2 : 2*w*Q*QV = -bE*w*Q^2+w*Q*H := by linear_combination w*Q*hTQ
  refine ⟨h1,h2,?_⟩
  rw [h2]
  have hn := mul_nonneg (mul_nonneg hbE hw) (sq_nonneg Q)
  have ha : Q*H ≤ |Q| *|H| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith only [hn,mul_le_mul_of_nonneg_left ha hw]

end CriticalCollapse.RrChainE

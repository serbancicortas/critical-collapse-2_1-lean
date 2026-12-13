module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Fwd.Regularity
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section

namespace CriticalCollapse.CextO

open Set

/-- The C_eps^+ interval in the background V coordinate, arXiv v1 L.2365-2368 and
L2318-2328: V = -|v|^(1/(2n)), starting at the regular centre v = u_eps. -/
noncomputable def forwardConeInterval (n : ℕ) (V0 ε : ℝ) : Set ℝ :=
  Icc (-|Elem.uEps ε| ^ (1 / (2 * (n : ℝ)))) V0

/-- R_eps = r_bg(u_eps,V0), and MG-APP-DATA. -/
noncomputable def forwardRadius (rbg : ℝ × ℝ → ℝ) (V0 ε : ℝ) : ℝ :=
  rbg (Elem.uEps ε, V0)

/-- The inverse V_eps of area radius on the actual outgoing C_eps^+ cone,
, arXiv v1 L.2365-2387. The inverse is
chosen only on the source's closed V interval; its inverse law follows from BN-02(v). -/
noncomputable def forwardAreaInverse (n : ℕ) (rbg : ℝ × ℝ → ℝ) (V0 ε : ℝ) : ℝ → ℝ :=
  Function.invFunOn (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε)

/-- The actual C_eps^+ area-radius datum d_eps(rho) = (1-eps) phi_bg(u_eps,V_eps(rho)),
 and arXiv v1 L.2368,L2318. This is the datum used by
C3-FWD, distinct from the backward member data on C_in^+ (graph note G1-F8). -/
noncomputable def forwardDatum (n : ℕ) (rbg φbg : ℝ × ℝ → ℝ) (V0 ε ρ : ℝ) : ℝ :=
  (1 - ε) * φbg (Elem.uEps ε, forwardAreaInverse n rbg V0 ε ρ)

/-- The exponent alpha_n in C3-D1,: 14/23 for n=4,
and 1 for n >= 5. Bounds using this exponent are allowed to depend on eps. -/
noncomputable def forwardHolderExponent (n : ℕ) : ℝ := if n = 4 then 14 / 23 else 1

/-- The exact statement of A:classicalContinuation. This interface allows the
continuation argument to use that statement as a hypothesis. -/
def ClassicalContinuationStatement : Prop :=
  ∀ (Λ : ℝ), Λ < 0 → ∀ (R : ℝ) (d : ℝ → ℝ),
    ContDiffOn ℝ 3 d (Icc 0 R) → ∀ (α : ℝ), 1 / 2 < α → ∀ (K : ℝ),
    (∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x - iteratedDerivWithin 3 d (Icc 0 R) y| ≤
        K * |x - y| ^ α) → ∀ (Ω r φ : ℝ × ℝ → ℝ),
    IsDevelopment 2 Λ R d (domainOfDependence R) Ω r φ →
    IsDevelopment 3 Λ R d (domainOfDependence R) Ω r φ

/-- Graph node C3-FWD/route-anchor (arXiv v1 L.2368,L2318):
the new carrier gives exactly the prescribed scalar trace along C_eps^+ whenever the
background radius is injective, as BN-02(v) supplies. -/
theorem forwardDatum_on_cone {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ} {V0 ε V : ℝ}
    (hinj : InjOn (fun W => rbg (Elem.uEps ε, W)) (forwardConeInterval n V0 ε))
    (hV : V ∈ forwardConeInterval n V0 ε) :
    forwardDatum n rbg φbg V0 ε (rbg (Elem.uEps ε, V)) =
      (1 - ε) * φbg (Elem.uEps ε, V) := by
  unfold forwardDatum forwardAreaInverse
  rw [hinj.leftInvOn_invFunOn hV]

/-- Graph node C3-FWD (C3-D1 at): the source data exponent
is strictly greater than 1/2 in both n cases. -/
theorem forwardHolderExponent_gt_half (n : ℕ) : 1 / 2 < forwardHolderExponent n := by
  unfold forwardHolderExponent
  split <;> norm_num

/-- Graph node C3-FWD: a development already filling
the whole finite triangle is maximal in its own regularity class. -/
theorem isMaximalDevelopment_of_fullTriangle {k : ℕ} {Λ R : ℝ} {d : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R d (domainOfDependence R) Ω r φ) :
    IsMaximalDevelopment k Λ R d (domainOfDependence R) Ω r φ := by
  refine ⟨hdev, ?_⟩
  intro D Ω' r' φ' hD hsub _ _ _
  exact Subset.antisymm hD.2.1 hsub

/-- Graph node C3-FWD/route-anchor: conditional
assembly for the actual C_eps^+ datum. The inputs are the exact continuation statement,
the area-radius Holder clause of C3-D1, and the maximal C2 development on T supplied by
C3-FWD#maximal-c2-is-T. No global smoothness or uniform-in-eps bound is required. -/
theorem c3Fwd_of_inputs
    (hContinuation : ClassicalContinuationStatement)
    {n : ℕ} (_hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0)
    (_hε : ε ∈ Ioo 0 εfam) {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
        (Icc 0 (forwardRadius rbg V0 ε)) ∧
      ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
        ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
        |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
            (Icc 0 (forwardRadius rbg V0 ε)) x -
          iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
            (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
          K * |x - y| ^ forwardHolderExponent n)
    (hmax : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ := by
  obtain ⟨hC3, K, hK⟩ := hD1
  exact hContinuation Λ hΛ _ _ hC3 _ (forwardHolderExponent_gt_half n) K hK Ω r φ hmax.1

/-- Graph node C3-FWD: from the route inputs, the actual
forward solution is a maximal classical C3 development on all of the closed T, and
its three fields have precisely orders (3,4,3), including all boundary pieces. -/
theorem c3Fwd_closedTriangle_of_inputs
    (hContinuation : ClassicalContinuationStatement)
    {n : ℕ} (hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0)
    (hε : ε ∈ Ioo 0 εfam) {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
        (Icc 0 (forwardRadius rbg V0 ε)) ∧
      ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
        ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
        |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
            (Icc 0 (forwardRadius rbg V0 ε)) x -
          iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
            (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
          K * |x - y| ^ forwardHolderExponent n)
    (hmax : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsMaximalDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ ∧
      ContDiffOn ℝ 3 Ω (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 4 r (domainOfDependence (forwardRadius rbg V0 ε)) ∧
      ContDiffOn ℝ 3 φ (domainOfDependence (forwardRadius rbg V0 ε)) := by
  have hdev := c3Fwd_of_inputs hContinuation hn hΛ hε hD1 hmax
  exact ⟨isMaximalDevelopment_of_fullTriangle hdev, c3Fwd_component_regularities hdev⟩

end CriticalCollapse.CextO

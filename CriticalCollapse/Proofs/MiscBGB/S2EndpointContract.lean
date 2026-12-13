module

public import CriticalCollapse.Proofs.MiscBGB.EndpointUniform
public import CriticalCollapse.Proofs.MiscBGB.JacobianChart
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- Source inverse outgoing coordinate on the closed strip (paper
L2686 and BDFAM-CLOSE L109: tilde-V=0 corresponds to V=0).
The inverse on the open part is extended by its source endpoint value.
The agreement theorem below identifies this endpoint extension with the
integral-coordinate inverse whenever that source chart is constructed. -/
noncomputable def closedStripInverse (inverseInterior : ℝ → ℝ) (w : ℝ) : ℝ :=
  if w = 0 then 0 else inverseInterior w

/-- Source-coordinate representation lemma for S2-AT0-E (arXiv v1 L.2745):
extending the inverse at zero preserves the actual integral inverse.
The full first-Jacobian package is used only to verify this representation,
and is not an assumption of the endpoint node theorem. -/
theorem closedStripInverse_eq_integralInverse {uE c eps V At : ℝ}
    {gamma : ℝ → ℝ} (hV : V ≤ 0) (hAt : 1 ≤ At)
    (hTildeVComparability : ∀ t ∈ Icc V 0,
      HasDerivWithinAt (stripOutgoingCoordinate uE c eps gamma)
        ((2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps))) (Icc V 0) t ∧
      At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) ≤
        (2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps)) ∧
      (2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps)) ≤ 4 * At) :
    closedStripInverse (Function.invFunOn
      (stripOutgoingCoordinate uE c eps gamma) (Icc V 0)) =
      Function.invFunOn (stripOutgoingCoordinate uE c eps gamma) (Icc V 0) := by
  have hk : 0 < At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) := by positivity
  have h0 := (stripOutgoingCoordinate_inverse_of_jacobian hV hk
    (fun t ht => ⟨(hTildeVComparability t ht).1,
      (hTildeVComparability t ht).2.1⟩)).2.1
  funext w
  by_cases hw : w = 0
  · subst w
    simpa only [closedStripInverse, ite_true] using h0.symm
  · simp only [closedStripInverse, hw, ite_false]

/-- Graph node S2-AT0-E (BDFAM-CLOSE L107-L116), direct predecessor
contract: the complete S2-C0 conclusion and complete RR-65-4 package
imply every endpoint k-family bound and order-zero gamma-bar. Coordinates
are already the source closed-strip coordinates, with the inverse extended
at the source origin. No construction of S2-C0 and no first-strip,
BD-V, or tilde-V Jacobian hypothesis is required. All output constants
precede the family index; all derivatives are within the frozen domain. -/
theorem s2At0E_of_graph_predecessors {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn Ve eps : J → ℝ} {inverseInterior : J → ℝ → ℝ} {Lambda A : ℝ}
    (hA : 1 ≤ A)
    (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
    (hw : ∀ j, Ve j ≤ 0)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
    (hi : ∀ j, De j ⊆ closure (interior (De j)))
    (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j) :
    let inverseChart : J → ℝ → ℝ := fun j => closedStripInverse (inverseInterior j)
    ∀
    (hS2C0 : ∃ U Cr Cru Cg Cn E : ℝ,
        0 < U ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
    (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ u ∈ Icc (uIn j) (Elem.uEps (eps j)),
          (∀ q : KFamily, |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| ≤
            C * |u| ^ (-q.weight)) ∧
          |bondiGammabar (De j) (re j) (u, 0)| ≤ C := by
  intro inverseChart hS2C0 hRR654
  obtain ⟨uR, Cr, Cru, Cg, Cn, eR, huR, hCr, hCru, hCg, hCn, heR, hC0⟩ := hS2C0
  let Jgood := {j : J // |uIn j| ≤ uR ∧ eps j ≤ eR}
  have hCgood := fun (j : Jgood) => hC0 j.1 j.2.1 j.2.2
  obtain ⟨C, hC, hEndpoint⟩ := endpoint_uniform_core (J := Jgood) hn
    (De := fun j => De j.1) (Omega2e := fun j => Omega2e j.1)
    (re := fun j => re j.1) (phie := fun j => phie j.1)
    (uIn := fun j => uIn j.1) (uEnd := fun j => Elem.uEps (eps j.1))
    (Ve := fun j => Ve j.1) (inverseChart := fun j => inverseChart j.1)
    hA hCr hCru hCg hCn (fun _ => by simp only [inverseChart, closedStripInverse, ite_true])
    (fun j => hsol j.1) (fun j => hi j.1) (fun j => hDomain j.1)
    (fun j => hu j.1) (fun j => hw j.1)
    (fun j p hp => ⟨(hCgood j p hp).1, (hCgood j p hp).2.1,
      (hCgood j p hp).2.2.1, (hCgood j p hp).2.2.2.1⟩)
    (fun j p hp => (hCgood j p hp).2.2.2.2) (fun j => hRR654 j.1)
  exact ⟨uR, C, eR, huR, hC, heR,
    fun j hj he u huI => hEndpoint ⟨j, hj, he⟩ u huI⟩

end CriticalCollapse.MiscBGB

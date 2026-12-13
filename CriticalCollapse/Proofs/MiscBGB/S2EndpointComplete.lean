module

public import CriticalCollapse.Proofs.MiscBGB.S2EndpointContract
public import CriticalCollapse.Proofs.MiscBGB.PositiveGeometryEnlarge

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- Graph node S2-AT0-E (BDFAM-CLOSE sections 2.1 and 2.3;
STRIP2-CLOSE sections 4.1--4.6). The S2-C0 input retains its combined G1
clause. The RR-65-4 input retains its own positive thresholds and coefficient,
all regularity clauses, all G0--G4 rows, S1 and both lapse rows L.2701/L.2715.
Only inside the proof are local row projections passed to the analytic core.
The closed source inverse has its prescribed endpoint value. -/
theorem s2At0E_of_full_predecessors {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn Ve eps : J → ℝ} {inverseInterior : J → ℝ → ℝ} {Lambda : ℝ}
    (hAdmissible : ∀ j, 0 < eps j ∧ eps j < Elem.eps1 (uIn j))
    (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
    (hw : ∀ j, Ve j ≤ 0)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
    (hi : ∀ j, De j ⊆ closure (interior (De j)))
    (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j) :
    let inverseChart : J → ℝ → ℝ := fun j => closedStripInverse (inverseInterior j)
    ∀
    (hS2C0 : ∃ U Cr Cru Cg Cn C1 E : ℝ,
        0 < U ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < C1 ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ) ∧
          |partialV (De j) (phie j) p| ≤ C1 *
            (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hRR654 : ∃ UG CG EG : ℝ, 0 < UG ∧ 0 < CG ∧ 0 < EG ∧
      ∀ j, |uIn j| ≤ UG → 0 < eps j → eps j < EG → eps j < Elem.eps1 (uIn j) → ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      CG⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      CG⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ CG * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      CG⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ CG * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)) ∧
      |partialU (De j) (phie j) p| ≤ CG * |p.1| ^ (-1 : ℝ)) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        ∀ u ∈ Icc (uIn j) (Elem.uEps (eps j)),
          (∀ q : KFamily, |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| ≤
            C * |u| ^ (-q.weight)) ∧
          |bondiGammabar (De j) (re j) (u, 0)| ≤ C := by
  intro inverseChart hS2C0 hRR654
  obtain ⟨uR, Cr, Cru, Cg, Cn, C1, eR, huR, hCr, hCru, hCg, hCn, _hC1, heR, hC0⟩ := hS2C0
  obtain ⟨UG, CG, EG, hUG, hCG, hEG, hG⟩ := hRR654
  let U := min uR UG
  let E := min eR (EG/2)
  let Jgood := {j : J // |uIn j| ≤ U ∧ eps j ≤ E}
  have hCgood (j : Jgood) := hC0 j.1
    (j.2.1.trans (min_le_left _ _)) (j.2.2.trans (min_le_left _ _))
  have hGgood (j : Jgood) := hG j.1
    (j.2.1.trans (min_le_right _ _)) (hAdmissible j.1).1
    ((j.2.2.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)) (hAdmissible j.1).2
  have hRows := rr65_enlarge_positive (J := Jgood) (n := n)
    (De := fun j => De j.1) (Omega2e := fun j => Omega2e j.1)
    (re := fun j => re j.1) (phie := fun j => phie j.1)
    (uIn := fun j => uIn j.1) (uEnd := fun j => Elem.uEps (eps j.1))
    (Ve := fun j => Ve j.1) (inverseChart := fun j => inverseChart j.1)
    (M := max 1 CG) hCG (le_max_right _ _) (by
      intro j
      obtain ⟨hp, hO, hr, H⟩ := hGgood j
      refine ⟨hp, hO, hr, ?_⟩
      intro p hp
      obtain ⟨rlo,rhi,glo,ghi,Olo,Ohi,p1,l1,r2,p2,l2,r3,p3,_s1⟩ := H p hp
      exact ⟨rlo,rhi,glo,ghi,Olo,Ohi,p1,l1,r2,p2,l2,r3,p3⟩)
  obtain ⟨C, hC, hEndpoint⟩ := endpoint_uniform_core (J := Jgood) hn
    (De := fun j => De j.1) (Omega2e := fun j => Omega2e j.1)
    (re := fun j => re j.1) (phie := fun j => phie j.1)
    (uIn := fun j => uIn j.1) (uEnd := fun j => Elem.uEps (eps j.1))
    (Ve := fun j => Ve j.1) (inverseChart := fun j => inverseChart j.1)
    (le_max_left _ _) hCr hCru hCg hCn
    (fun _ => by simp only [inverseChart, closedStripInverse, ite_true])
    (fun j => hsol j.1) (fun j => hi j.1) (fun j => hDomain j.1)
    (fun j => hu j.1) (fun j => hw j.1)
    (fun j p hp => ⟨(hCgood j p hp).1, (hCgood j p hp).2.1,
      (hCgood j p hp).2.2.1, (hCgood j p hp).2.2.2.1⟩)
    (fun j p hp => (hCgood j p hp).2.2.2.2.1) hRows
  exact ⟨U, C, E, lt_min huR hUG, hC, lt_min heR (half_pos hEG),
    fun j hj he u huI => hEndpoint ⟨j, hj, he⟩ u huI⟩

end CriticalCollapse.MiscBGB

module

public import CriticalCollapse.Proofs.Ap263.Core
public import CriticalCollapse.Proofs.Ap263.Geometry

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Geom Geom2 LocRi191 Gcc258

/-- Graph node GT-CONT-AP, rectangle form:
on D_max intersect compact backward-past P, the radius lower bound and
squared-lapse upper bound off the known data region give a uniform C1 bound.
The theorem holds for any backward development, hence for the maximal one.
The displayed constant depends only on |Lambda|, r0, M, CZ and Delta;
max(M,0) and max(CZ,1) merely choose admissible positive upper bounds. -/
theorem gtContAp_typeR {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M CZ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂) ∅ a Ωd rd φd)
    (_hΛ : Λ < 0) (hu : u₁ < u₂) (hv : v₁ < v₂)
    {P : Set (ℝ × ℝ)} (_hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M)
    (hCZ : ∀ p ∈ (d.domain ∩ P) ∩ closure (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ CZ) :
    ∀ p ∈ d.domain ∩ P,
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
        firstOrderBound Λ r₀ (max M 0) (max CZ 1) ((u₂-u₁)+(v₂-v₁)) := by
  let S := d.domain ∩ P
  let Z := dataR u₁ u₂ v₁ v₂ ∩ S
  have hS : IsBPast (kR u₁ u₂ v₁ v₂) S := bPast_inter d.past hP
  have hZ : IsBPast (kR u₁ u₂ v₁ v₂) Z := bPast_inter (dataR_bPast hu.le hv.le) hS
  have hacc := rectangle_accumulation hu hv d.relativeOpen
  apply apriori_core d.solution inter_subset_left hacc (isCompact_kR _ _ _ _) hS
    inter_subset_right (fun q hq => ⟨hq.1.2,hq.2.1⟩)
    (fun q hq => by unfold tG2; have := hq.1.1; have := hq.2.2; linarith)
    (by linarith) hr₀ (le_max_right _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun p hp => (hbound p hp).1)
    (fun p hp => (hbound p hp).2.trans (le_max_left _ _))
    (fun p hp => (hCZ p hp).trans (le_max_left _ _))
  intro q hq
  obtain ⟨⟨lu,uu,eu,ru,nu⟩,⟨lv,uv,ev,rv,nv⟩⟩ :=
    stoppedRays_typeR hS hZ inter_subset_right (fun _ hp => hp) hq
  have hqK := hS.1 hq
  exact ⟨lu,uv,by linarith [hqK.1.1],by linarith [hqK.2.2],eu,ev,ru,rv,nu,nv⟩

/-- Graph node GT-CONT-AP, mixed form:
the known region is S intersect N(delta_c/4,a_N/2), with the C1 bound
provided by GT-CONT-C on the closed half collar. The only off-collar field
hypotheses are r>=r0 and Omega_xi^2<=M. The explicit constant depends only
on |Lambda|, r0, M, CN and Delta, uniformly over the development and P. -/
theorem gtContAp_typeM {k : ℕ} {Λ u₁ uS X₂ r₀ M CN δc aN : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂) centerLine a Ωd rd φd)
    (_hΛ : Λ < 0) (hu : u₁ < uS) (hv : uS < X₂)
    {P : Set (ℝ × ℝ)} (_hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hδ : 0 < δc) (ha : 0 < aN) (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δc/4) (aN/2),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M)
    (hCN : ∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ CN) :
    ∀ p ∈ d.domain ∩ P,
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
        firstOrderBound Λ r₀ (max M 0) (max CN 1) ((uS-u₁)+(X₂-u₁)) := by
  let S := d.domain ∩ P
  let N := mixedCollar u₁ uS X₂ (δc/4) (aN/2)
  let Z := S ∩ N
  have hS : IsBPast (kM u₁ uS X₂) S := bPast_inter d.past hP
  have hc := gtContC_collarGeometry hu.le hv.le (by positivity : 0 < δc/4) (by positivity : 0 < aN/2)
  have hZ : IsBPast (kM u₁ uS X₂) Z := bPast_inter hS hc.2.1
  have hDZ : dataM u₁ uS X₂ ∩ S ⊆ Z := fun _ hp => ⟨hp.2,hc.2.2 hp.1⟩
  have hcl : closure Z ⊆ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)) := by
    apply closure_mono
    intro p hp
    refine ⟨hp.2.1,?_⟩
    rcases hp.2.2 with hh | hh
    · exact Or.inl (by linarith)
    · exact Or.inr hh
  have hb : ∀ p ∈ S \ Z, r₀ ≤ d.radius p ∧ d.lapse p ≤ M := by
    intro p hp
    exact hbound p ⟨hp.1,fun hn => hp.2 ⟨hp.1,hn⟩⟩
  have hacc := mixed_accumulation hu hv d.relativeOpen
  apply apriori_core d.solution inter_subset_left hacc (isCompact_kM _ _ _) hS
    inter_subset_left (fun q hq => ⟨hq.2.1,hq.1.trans hq.2.2.1⟩)
    (fun q hq => by unfold tG2; have := hq.1; have := hq.2.2.2; linarith)
    (by linarith) hr₀ (le_max_right _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (fun p hp => (hb p hp).1)
    (fun p hp => (hb p hp).2.trans (le_max_left _ _))
    (fun p hp => (hCN p (hcl hp.2)).trans (le_max_left _ _))
  intro q hq
  obtain ⟨⟨lu,uu,eu,ru,nu⟩,⟨lv,uv,ev,rv,nv⟩⟩ :=
    stoppedRays_typeM hu hv hS hZ inter_subset_left hDZ hq
  have hqK := hS.1 hq
  have huu : uZ Z q ≤ uS := uu.trans (min_le_left _ _)
  exact ⟨lu,uv,by linarith [hqK.1],by linarith [hqK.2.2.2,hqK.1],eu,ev,ru,rv,nu,nv⟩

end CriticalCollapse.Ap263

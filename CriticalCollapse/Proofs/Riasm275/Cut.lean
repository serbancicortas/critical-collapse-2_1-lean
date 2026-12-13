module

public import CriticalCollapse.Proofs.Riabc272.Setup
public import CriticalCollapse.Proofs.Riabc272.Bs2
public import CriticalCollapse.Proofs.Boot271.Mixed

@[expose] public section
namespace CriticalCollapse.Riasm275
open Riabc272 Set Geom LocRi191 Gcc258 Ri211 GarfExact CentreExt

/-- Graph node RIA-SM, finite-order compact-cutoff bootstrap (using L235–280): for every s the artificial-cone maximal development contains all
of P_s, and all three source bootstrap functionals improve to one half.
BS0–BS3, the cone, and all centre jets are proved internally from bare data. -/
theorem riaSm_cut {k : ℕ} (hk : 2 ≤ k) {Λ c K uIn s : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (hus : uIn < s) (hs : s < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K) :
    ∃ η > 0, ∃ XL : ℝ → ℝ × ℝ × ℝ,
      ∃ d : BackwardDevelopment k Λ (kM uIn s (s+η)) (dataM uIn s (s+η))
        centerLine (phiCenterLog c)
        (fun p => Real.exp (mixedDatum s (phiCenterLog c) XL p).2.1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).1)
        (fun p => (mixedDatum s (phiCenterLog c) XL p).2.2),
        IsMaximalBackwardDevelopment d ∧
        HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar ∧
        d.domain ⊆ D0 ∧ regionCut (c^2) K uIn s ⊆ d.domain ∧
        ∀ i, ∀ p ∈ regionCut (c^2) K uIn s,
          bootstrapQ c d.domain d.lapse d.radius d.scalar i p ≤ 1/2 := by
  obtain ⟨η,hη,XL,d,hd,⟨Ω,r,φ,hdata⟩,hcenter,hD0,hPc,hP,hq⟩ :=
    riaBc_cut_setup (c := c) hk hΛ hK hus hs
  let d2 : BackwardDevelopment 2 Λ (kM uIn s (s+η)) (dataM uIn s (s+η))
      centerLine (phiCenterLog c)
      (fun p => Real.exp (mixedDatum s (phiCenterLog c) XL p).2.1)
      (fun p => (mixedDatum s (phiCenterLog c) XL p).1)
      (fun p => (mixedDatum s (phiCenterLog c) XL p).2.2) :=
    { domain := d.domain, lapse := d.lapse, radius := d.radius, scalar := d.scalar,
      sub := d.sub, relativeOpen := d.relativeOpen, past := d.past, contains := d.contains,
      solution := gtContU_solution_two d.solution, data := d.data,
      positive := d.positive, centre := d.centre }
  let P := regionCut (c^2) K uIn s
  let q := bootstrapQ c d.domain d.lapse d.radius d.scalar
  have hcl : closure (P \ (∅ : Set (ℝ × ℝ))) = P := by
    rw [sdiff_empty,hPc.isClosed.closure_eq]
  have hq' : ∀ i, ContinuousOn (q i) (d.domain ∩ closure (P \ ∅)) := by
    rw [hcl]
    exact hq
  have hpastG {G : Set (ℝ × ℝ)} (hGp : IsBPast (kM uIn s (s+η)) G)
      (hG : G ⊆ d.domain ∩ P) : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G := by
    intro p hp z hz
    have hpK := hGp.1 hp
    have hzK : z ∈ kM uIn s (s+η) :=
      ⟨hpK.1.trans hz.1,hz.2.1.trans (hz.2.2.trans (hG hp).2.2),
        hz.2.1,hz.2.2.trans hpK.2.2.2⟩
    exact hGp.2 p hp z hzK ⟨hz.1,hz.2.2⟩
  have hbs1 : ∀ i, ∀ p ∈ d.domain ∩ closure (P \ ∅),
      tauM p = 0 ∨ p ∈ (∅ : Set (ℝ × ℝ)) → q i p ≤ 1 := by
    intro i p hp ht
    rcases ht with ht | ht
    · have he : p.1 = p.2 := by change p.2-p.1 = 0 at ht; linarith
      have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      change bootstrapQ c d.domain d.lapse d.radius d.scalar i p ≤ 1
      rw [ep,riaBc_bs1 d.solution hcenter hD0 (by rw [← ep]; exact hp.1)]
      norm_num
    · exact ht.elim
  have hbs2 : ∀ G, IsCompact G → IsBPast (kM uIn s (s+η)) G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1) →
      ∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1/2 := by
    intro G _ hGp _ hG hqG
    have hh := riaBc_bs2 d2 hΛ hc hc1 hK hus hs hcenter hD0 hG hGp hcut
      (fun i p hp => hqG i p ⟨hp,hcl.symm ▸ (hG hp).2⟩)
    exact fun i p hp => hh i p hp.1
  have hbs3 : ∀ G, IsCompact G → IsBPast (kM uIn s (s+η)) G →
      (∅ : Set (ℝ × ℝ)) ⊆ G → G ⊆ d.domain ∩ P →
      (∀ i, ∀ p ∈ G ∩ closure (P \ ∅), q i p ≤ 1) →
      ∀ p ∈ G ∩ closure (P \ ∅), (1/4)*(p.2-p.1) ≤ d.radius p ∧
        d.lapse p ≤ 6*(|uIn|/|s|)^(c^2) := by
    intro G _ hGp _ hG hqG
    have hh := riaBc_bs3 d.solution (fun p hp => (hG hp).1)
      (fun p hp => (hG hp).2) (hpastG hGp hG)
      (fun t ht => (hcenter.1 (t,t) (hG ht).1).2.mpr rfl)
      hΛ hc hc1 hK (hus.trans hs) hs hcut
      (fun i p hp => hqG i p ⟨hp,hcl.symm ▸ (hG hp).2⟩)
    exact fun p hp => hh p hp.1
  have hEmpty : IsBPast (kM uIn s (s+η)) (∅ : Set (ℝ × ℝ)) :=
    ⟨empty_subset _,fun _ hp => hp.elim⟩
  have H := Boot271.gtContBoot_typeM (P₀ := ∅) (P := P) (m := 3)
    (c₀ := 1/4) (c₁ := 1/4) (M₀ := 1) (M₁ := 6*(|uIn|/|s|)^(c^2))
    hΛ hdata d hd (by norm_num) (by norm_num) isCompact_empty hEmpty hPc hP
    (empty_subset _) (empty_subset _) q hq' (fun _ hp => hp.elim) hbs1 hbs2 hbs3
  rw [hcl] at H
  exact ⟨η,hη,XL,d,hd,hcenter,hD0,H⟩

end CriticalCollapse.Riasm275

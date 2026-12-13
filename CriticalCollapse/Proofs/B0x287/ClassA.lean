module

public import CriticalCollapse.Proofs.B0x287.Gauge
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0 DoubleNull Geom GtMisc
open scoped ContDiff

/-- The union of the pasts of centre points below v_star,:
D_0^< = {0 <= u <= v < v_star}. -/
def modelPast (vStar : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < vStar}

/-- Graph node B0-CLASS-a#a1-paper-gauge-smoothness:
the full RII-SM export at every finite order gives C-infinity on the actual paper domain,
including its centre and initial edge in the within-domain sense. -/
theorem b0ClassA1_of_inputs {uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hRIISM : ∀ k : ℕ, ContDiffOn ℝ k Ω2 (b0D uIn) ∧
      ContDiffOn ℝ k r (b0D uIn) ∧ ContDiffOn ℝ k φ (b0D uIn)) :
    ContDiffOn ℝ ∞ Ω2 (b0D uIn) ∧ ContDiffOn ℝ ∞ r (b0D uIn) ∧
      ContDiffOn ℝ ∞ φ (b0D uIn) :=
  ⟨contDiffOn_infty.mpr (fun k => (hRIISM k).1),
    contDiffOn_infty.mpr (fun k => (hRIISM k).2.1),
    contDiffOn_infty.mpr (fun k => (hRIISM k).2.2)⟩

/-- Graph node B0-CLASS-a#a2-gauge-change (L.539-543), regularity transport
intermediate: the landed GT-32 class clause at every order transports C-infinity
through a specified smooth null reparametrization. -/
theorem b0ClassA2_smoothTransport {Db D : Set (ℝ × ℝ)} {I I' J J' : Set ℝ}
    {f fi g gi : ℝ → ℝ} {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ}
    (hR : ∀ k : ℕ, IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q)
    (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω (f q.1, g q.2) =
      Ωb q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hB0CLASSa1 : ContDiffOn ℝ ∞ Ωb Db ∧ ContDiffOn ℝ ∞ rb Db ∧ ContDiffOn ℝ ∞ φb Db) :
    ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D := by
  have hfin : ∀ k : ℕ, ContDiffOn ℝ k Ω D ∧
      ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D := by
    intro k
    exact (contDiff_reparam_iff (hR k) hr hφ hΩ).2
      ⟨hB0CLASSa1.1.of_le (by simp), hB0CLASSa1.2.1.of_le (by simp),
        hB0CLASSa1.2.2.of_le (by simp)⟩
  exact ⟨contDiffOn_infty.mpr (fun k => (hfin k).1),
    contDiffOn_infty.mpr (fun k => (hfin k).2.1.of_le (by norm_cast; omega)),
    contDiffOn_infty.mpr (fun k => (hfin k).2.2)⟩

/-- Graph node B0-CLASS-a#a4-centre-points-see-Cinf (L.544-550), development
intermediate: the landed GT-19 domain-of-dependence theorem identifies every field
on the full past box of a centre point, including the centre and initial edge. -/
theorem b0ClassA4_fromDevelopments {Λ rIn vStar s : ℝ} {φ0 φd : ℝ → ℝ}
    {D' : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hbg : IsDevelopment 3 Λ rIn φ0 (gaugeD rIn vStar) Ω r φ)
    (hdev : IsDevelopment 3 Λ rIn φd D' Ω' r' φ')
    (hdata : EqOn φd φ0 (Icc 0 (vStar / 2)))
    (hpoint : (s,s) ∈ D') (hs : s < vStar) (hvs : vStar ≤ 2 * rIn)
    (hsmooth : ContDiffOn ℝ ∞ Ω (modelPast vStar) ∧
      ContDiffOn ℝ ∞ r (modelPast vStar) ∧ ContDiffOn ℝ ∞ φ (modelPast vStar)) :
    pastBox rIn (s,s) ⊆ D' ∧ pastBox rIn (s,s) ⊆ modelPast vStar ∧
    modelPast vStar ⊆ gaugeD rIn vStar ∧
    EqOn (fieldTuple Ω' r' φ') (fieldTuple Ω r φ) (pastBox rIn (s,s)) ∧
    ContDiffOn ℝ ∞ Ω' (pastBox rIn (s,s)) ∧
    ContDiffOn ℝ ∞ r' (pastBox rIn (s,s)) ∧
    ContDiffOn ℝ ∞ φ' (pastBox rIn (s,s)) := by
  have hpD : pastBox rIn (s,s) ⊆ D' := fun q hq =>
    hdev.2.2.2.1 (s,s) hpoint q hq.1 hq.2.1 hq.2.2
  have hpS : pastBox rIn (s,s) ⊆ modelPast vStar := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, hq.2.2.trans_lt hs⟩
  have hSD : modelPast vStar ⊆ gaugeD rIn vStar :=
    fun q hq => ⟨⟨hq.1, hq.2.1, hq.2.2.le.trans hvs⟩, hq.2.1.trans_lt hq.2.2⟩
  have hpB : pastBox rIn (s,s) ⊆ gaugeD rIn vStar :=
    fun q hq => hSD (hpS hq)
  have he := GtCore148.gt19_domainOfDependence hdev hbg hdata
  have heq : EqOn (fieldTuple Ω' r' φ') (fieldTuple Ω r φ) (pastBox rIn (s,s)) := by
    intro q hq
    apply he
    refine ⟨⟨hpD hq, hpB hq⟩, ?_⟩
    change q.2 ≤ 2 * (vStar / 2)
    have hqs : q.2 ≤ s := hq.2.2
    linarith
  have hΩeq : EqOn Ω' Ω (pastBox rIn (s,s)) :=
    fun q hq => congrArg (fun t : ℝ × ℝ × ℝ => t.2.1) (heq hq)
  have hreq : EqOn r' r (pastBox rIn (s,s)) :=
    fun q hq => congrArg Prod.fst (heq hq)
  have hφeq : EqOn φ' φ (pastBox rIn (s,s)) :=
    fun q hq => congrArg (fun t : ℝ × ℝ × ℝ => t.2.2) (heq hq)
  exact ⟨hpD, hpS, hSD, heq, (hsmooth.1.mono hpS).congr hΩeq,
    (hsmooth.2.1.mono hpS).congr hreq, (hsmooth.2.2.mono hpS).congr hφeq⟩

end CriticalCollapse.B0x287

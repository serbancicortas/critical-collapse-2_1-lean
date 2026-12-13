module

public import CriticalCollapse.Proofs.Rs264.Geometry
public import CriticalCollapse.Proofs.LocRi191.Gluing
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section
namespace CriticalCollapse.Rs264
open Set Filter Topology CentreExt DoubleNull

/-- Graph node GT-CT-RS: a local
C2 regular-centre restart solution agreeing on the overlap glues to a frozen
development on exactly D', retaining the original fields throughout D. -/
theorem gtCtRs_glue {Λ R a l b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Ωn rn φn : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hl : 0 ≤ l) (hab : a < b) (hbl : b ≤ a+l)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle a b) Ωn rn φn)
    (hc : HasRegularCentreOn Λ (centreTriangle a b) centerLine Ωn rn)
    (heq : ∀ p ∈ D ∩ centreTriangle a b,
      Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p) :
    ∃ Ωg rg φg : ℝ × ℝ → ℝ,
      IsDevelopment 2 Λ R d (restartDomain D R a b) Ωg rg φg ∧
      EqOn Ωg Ω D ∧ EqOn rg r D ∧ EqOn φg φ D ∧
      EqOn Ωg Ωn (centreTriangle a b) ∧
      EqOn rg rn (centreTriangle a b) ∧ EqOn φg φn (centreTriangle a b) := by
  classical
  let E := restartDomain D R a b
  let Q := centreTriangle a b
  let Ωg := fun p => if p ∈ D then Ω p else Ωn p
  let rg := fun p => if p ∈ D then r p else rn p
  let φg := fun p => if p ∈ D then φ p else φn p
  have hgo : ∀ p ∈ D, Ωg p = Ω p ∧ rg p = r p ∧ φg p = φ p := by
    intro p hp
    simp [Ωg,rg,φg,hp]
  have hgn : ∀ p ∈ Q, Ωg p = Ωn p ∧ rg p = rn p ∧ φg p = φn p := by
    intro p hp
    by_cases ho : p ∈ D
    · have hh := heq p ⟨ho,hp⟩
      simp only [Ωg,rg,φg,ho,ite_true]
      exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
    · simp [Ωg,rg,φg,ho]
  obtain ⟨hDE,hET,hopen,hpast,hcone⟩ := gtCtRs_domain hd hS hl hbl
  change D ⊆ E at hDE
  change E ⊆ domainOfDependence R at hET
  change (∃ U, IsOpen U ∧ E = U ∩ domainOfDependence R) at hopen
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  have hQT : Q ⊆ domainOfDependence R := by
    have ht := hd.2.1 (hS (a+l) ⟨by linarith,le_rfl⟩)
    intro p hp
    exact ⟨ht.1.trans hp.1,hp.2.1,hp.2.2.trans (hbl.trans ht.2.2)⟩
  have hgold (p : ℝ × ℝ) (hp : p ∈ D) : D =ᶠ[𝓝 p] E := by
    have hpU : p ∈ U := (hDU ▸ hp).1
    filter_upwards [hU.mem_nhds hpU] with q hqU
    apply propext
    exact ⟨fun hq => hDE hq,fun hq => hDU ▸ ⟨hqU,hET hq⟩⟩
  have hgnew (p : ℝ × ℝ) (hp : p ∈ E) (hn : p ∉ D) : Q =ᶠ[𝓝 p] E := by
    have hpn := gtCtRs_newPoint hd hS hl hbl hp hn
    have hnhood : {q : ℝ × ℝ | a < q.1 ∧ q.2 < b} ∈ 𝓝 p :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds hpn
    filter_upwards [hnhood] with q hq
    apply propext
    constructor
    · intro hqQ
      exact Or.inr ⟨hQT hqQ,hq.1.le,hq.2⟩
    · intro hqE
      exact ⟨hq.1.le,(hET hqE).2.1,hq.2.le⟩
  have hE : UniqueDiffOn ℝ E := by
    obtain ⟨W,hW,hEW⟩ := hopen
    rw [hEW,inter_comm]
    exact (uniqueDiffOn_centreTriangle (by linarith [hd.1] : (0:ℝ) < 2*R)).inter hW
  have hsol : IsDoubleNullSolution 2 Λ E Ωg rg φg := by
    apply LocRi191.doubleNullSolution_of_local_models le_rfl hE
    intro p hp
    by_cases ho : p ∈ D
    · exact ⟨D,Ω,r,φ,ho,hd.2.2.2.2.2.1,hgold p ho,
        fun q hq => (hgo q hq).1,fun q hq => (hgo q hq).2.1,
        fun q hq => (hgo q hq).2.2⟩
    · have hpT := hET hp
      have hpn := gtCtRs_newPoint hd hS hl hbl hp ho
      exact ⟨Q,Ωn,rn,φn,⟨hpn.1.le,hpT.2.1,hpn.2.le⟩,hs,hgnew p hp ho,
        fun q hq => (hgn q hq).1,fun q hq => (hgn q hq).2.1,
        fun q hq => (hgn q hq).2.2⟩
  refine ⟨Ωg,rg,φg,⟨hd.1,hET,hopen,hpast,hcone,hsol,?_,?_,?_⟩,
    fun p hp => (hgo p hp).1,fun p hp => (hgo p hp).2.1,
    fun p hp => (hgo p hp).2.2,fun p hp => (hgn p hp).1,
    fun p hp => (hgn p hp).2.1,fun p hp => (hgn p hp).2.2⟩
  · intro p hp
    by_cases ho : p ∈ D
    · rw [(hgo p ho).2.1]
      exact hd.2.2.2.2.2.2.1 p ho
    · have hpn := gtCtRs_newPoint hd hS hl hbl hp ho
      have hpQ : p ∈ Q := ⟨hpn.1.le,(hET hp).2.1,hpn.2.le⟩
      rw [(hgn p hpQ).2.1]
      by_cases he : p ∈ centerLine
      · exact ⟨(hc.1 p ⟨hpQ,he⟩).ge,⟨fun _ => he,fun _ => hc.1 p ⟨hpQ,he⟩⟩⟩
      · have hrp := hc.2.1 p ⟨hpQ,he⟩
        exact ⟨hrp.le,⟨fun hz => False.elim (hrp.ne' hz),fun hh => False.elim (he hh)⟩⟩
  · intro p hp he
    by_cases ho : p ∈ D
    · have hm := CextO.hawkingMass_germ_eq (Λ := Λ) (hgold p ho)
        (hgo p ho).1.symm
        (Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (hgo q hq).2.1.symm))
        (hgo p ho).2.1.symm
      exact hm.symm.trans (hd.2.2.2.2.2.2.2.1 p ho he)
    · have hpn := gtCtRs_newPoint hd hS hl hbl hp ho
      have hpQ : p ∈ Q := ⟨hpn.1.le,(hET hp).2.1,hpn.2.le⟩
      have hm := CextO.hawkingMass_germ_eq (Λ := Λ) (hgnew p hp ho)
        (hgn p hpQ).1.symm
        (Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (hgn q hq).2.1.symm))
        (hgn p hpQ).2.1.symm
      exact hm.symm.trans (hc.2.2 p ⟨hpQ,he⟩)
  · intro p hp
    have ho := hd.2.2.2.2.1 hp
    rw [(hgo p ho).2.1,(hgo p ho).2.2]
    exact hd.2.2.2.2.2.2.2.2 p hp

end CriticalCollapse.Rs264

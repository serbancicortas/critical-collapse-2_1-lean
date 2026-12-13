module

public import CriticalCollapse.Proofs.LocexRi184.Lapse
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.Prio9
open Set B0 DoubleNull

/-- Graph node BN-06, background centre normalization
: the source
axis radius, slope, mass and scalar profile determine every clause of
the frozen centre-data carrier. The lapse value and all first centre
jets are derived from the equations, rather than supplied as extra data. -/
theorem bn06_backgroundCentreData {Λ uIn q : ℝ} {W r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (b0D uIn) W r φ)
    (hz : ∀ t ∈ Ico uIn 0, r (t,t) = 0)
    (hv : ∀ t ∈ Ico uIn 0, partialV (b0D uIn) r (t,t) = 1/2)
    (hm : ∀ t ∈ Ico uIn 0, hawkingMass Λ (b0D uIn) W r (t,t) = 0)
    (hp : ∀ t ∈ Ico uIn 0, φ (t,t) = -q*Real.log (-t))
    (hr : ∀ p ∈ b0D uIn, (p.2-p.1)/2 ≤ r p) :
    HasCenterData (b0D uIn) (fun t => -q*Real.log (-t)) W r φ := by
  let D := b0D uIn
  let tube (s : ℝ) (hsi : s ∈ Ico uIn 0) : J0c.RegularCentre := {
    D := D, a := s, b := s/2, h := -s/4, Λ := Λ
    radius := r, scalar := φ, lapse := W
    hab := by linarith [hsi.2]
    hb := by linarith [hsi.2]
    hh := by linarith [hsi.2]
    unique := hs.2.1
    radiusC2 := hs.2.2.2.1.of_le (by norm_num)
    scalarC2 := hs.2.2.2.2.1
    segment := by
      intro t ht x hx
      exact ⟨hsi.1.trans ht.1,by linarith [hx.1],by linarith [ht.2,hx.2,hsi.2]⟩
    radiusZero := fun t ht => hz t ⟨hsi.1.trans ht.1,by linarith [ht.2,hsi.2]⟩
    radiusV := fun t ht => hv t ⟨hsi.1.trans ht.1,by linarith [ht.2,hsi.2]⟩
    waveScalar := fun p hp => (hs.2.2.2.2.2.2 p hp).1
    waveRadius := fun p hp => (hs.2.2.2.2.2.2 p hp).2.1 }
  have one (t : ℝ) (hti : t ∈ Ico uIn 0) : W (t,t) = 1 := by
    let C := tube t hti
    have ht : t ∈ Icc C.a C.b := ⟨le_rfl,by dsimp [C,tube]; linarith [hti.2]⟩
    have hu := J0c.rr63Dc2J0_radiusU C ht
    change partialU D r (t,t) = -1/2 at hu
    have he := hm t hti
    unfold hawkingMass at he
    rw [hz t hti,hv t hti,hu] at he
    have hpos := hs.2.2.2.2.2.1 (t,t) (show (t,t) ∈ D from ⟨hti.1,le_rfl,hti.2⟩)
    field_simp [hpos.ne'] at he
    nlinarith only [he]
  refine ⟨?_,?_⟩
  · intro p hpd
    have hpn : 0 ≤ r p := (by linarith [hpd.2.1] : 0 ≤ (p.2-p.1)/2).trans (hr p hpd)
    refine ⟨hpn,?_⟩
    constructor
    · intro hzero
      change p.1 = p.2
      linarith [hr p hpd,hpd.2.1]
    · intro heq
      change p.1 = p.2 at heq
      have he : p = (p.1,p.1) := Prod.ext rfl heq.symm
      rw [he]
      exact hz p.1 ⟨hpd.1,by linarith [hpd.2.2]⟩
  · rintro ⟨t,v⟩ hpd heq
    dsimp only at heq
    subst v
    have hti : t ∈ Ico uIn 0 := ⟨hpd.1,hpd.2.2⟩
    let C := tube t hti
    have ht : t ∈ Icc C.a C.b := ⟨le_rfl,by dsimp [C,tube]; linarith [hti.2]⟩
    have htrace : EqOn C.trace (fun z => -q*Real.log (-z)) (Icc C.a C.b) := by
      intro z hz
      exact hp z ⟨hti.1.trans hz.1,by dsimp [C,tube] at hz; linarith [hz.2,hti.2]⟩
    have hdF : DifferentiableAt ℝ (fun z : ℝ => -q*Real.log (-z)) t :=
      ((differentiableAt_id.neg).log (neg_ne_zero.mpr hti.2.ne)).const_mul (-q)
    have hder : derivWithin C.trace (Icc C.a C.b) t =
        deriv (fun z : ℝ => -q*Real.log (-z)) t := by
      rw [derivWithin_congr htrace (htrace ht)]
      exact hdF.derivWithin (uniqueDiffOn_Icc C.hab t ht)
    have hsum := J0c.rr63Dc2J0_traceFirst C ht
    have hequal := J0c.rr63Dc2J0_scalarFirst C ht
    rw [hder] at hsum
    change _ = partialU D φ (t,t)+partialV D φ (t,t) at hsum
    change partialU D φ (t,t) = partialV D φ (t,t) at hequal
    have hlog := LocexRi184.riaJet_lapse C hs
      (fun z hz => one z ⟨hti.1.trans hz.1,by dsimp [C,tube] at hz; linarith [hz.2,hti.2]⟩) ht
    have dif := hs.2.2.1.differentiableOn (by norm_num) (t,t) hpd
    have hne := (hs.2.2.2.2.2.1 (t,t) hpd).ne'
    have hu := hlog.2.1
    have hvl := hlog.2.2
    change partialU D (fun p => Real.log (W p)) (t,t) = 0 at hu
    change partialV D (fun p => Real.log (W p)) (t,t) = 0 at hvl
    rw [GT03.partialU_log (hs.2.1 _ hpd) dif hne,one t hti,inv_one,one_mul] at hu
    rw [GT03.partialV_log (hs.2.1 _ hpd) dif hne,one t hti,inv_one,one_mul] at hvl
    exact ⟨hv t hti,hp t hti,by linarith,by linarith,one t hti,hu,hvl⟩

end CriticalCollapse.Prio9

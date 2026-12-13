module

public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Proofs.RiiEps.BackgroundShift
public import CriticalCollapse.Proofs.RiiEps.ConeTransfer
public import CriticalCollapse.Proofs.RiiEps.SourceWidth

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- The original lapse of the fixed background, expressed in the negative
centre-normalized chart (BRANCH-ZERO L.8–10). -/
noncomputable def backgroundOriginalLapse (n : ℕ) (Omega2 : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  Omega2 (B0.toUV n p) / (2*(n : ℝ)*|B0.b0Vchart n p.2|^(2*(n : ℝ)-1))

/-- The induced scalar datum of the single fixed background on its whole
incoming cone (BRANCH-ZERO L.445–450, L.474–479): F(V)=2r(u_in,V),
phi_0(rho)=phi(u_in,F^{-1}(2rho)). -/
noncomputable def backgroundConeData (n : ℕ) (uIn V0 : ℝ)
    (r phi : ℝ × ℝ → ℝ) (rho : ℝ) : ℝ :=
  phi (uIn, Function.invFunOn (fun V => 2*r (uIn,V))
    (Icc (B0.b0VGamma n uIn) V0) (2*rho))

/-- Graph node RIIE1-BGREG (review C-BG), physical interval helper:
the original negative half-cone lies above radius |u_in|/4 and below the
actual V=0 radius. These facts follow from B0-MONO and continuity of the
fixed joined solution, including the seam. -/
theorem background_physical_radius_range
    {n : ℕ} (hn : 1 ≤ n) {L uIn V0 : ℝ} (huIn : uIn < 0) (hV0 : 0 ≤ V0)
    {Omega2 r phi : ℝ × ℝ → ℝ}
    (sol : IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi)
    (original : IsDoubleNullSolution 2 L (B0.b0D uIn)
      (backgroundOriginalLapse n Omega2) (r ∘ B0.toUV n) (phi ∘ B0.toUV n))
    (mono : ∀ p ∈ B0.b0D uIn,
      1/2 ≤ partialV (B0.b0D uIn) (r ∘ B0.toUV n) p ∧
      (p.2-p.1)/2 ≤ r (B0.toUV n p)) :
    ∀ v ∈ Icc (uIn/2) 0,
      |uIn|/4 ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,0) := by
  have hq : 0 < 1/(2*(n : ℝ)) := B0.chartExp_pos hn
  have hz : B0.b0Vchart n 0 = 0 := by
    unfold B0.b0Vchart
    rw [abs_zero,Real.zero_rpow hq.ne',neg_zero]
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hmap : MapsTo (fun v => (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0)
      (B0.b0P n uIn V0) := by
    intro v hv
    have hvlo : uIn ≤ v := by linarith [hv.1]
    by_cases hv0 : v < 0
    · exact ⟨le_rfl,huIn,(B0.b0Vchart_le_iff hn huIn hv0).2 hvlo,
        (B0.b0Vchart_neg hv0).le.trans hV0⟩
    · have heq : v = 0 := by linarith [hv.2]
      subst v
      exact ⟨le_rfl,huIn,by simpa only [hz] using hGamma.le,by simpa only [hz] using hV0⟩
  have hchart : Continuous (B0.b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hq.le)).neg
  have hc : ContinuousOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0) :=
    sol.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk hchart).continuousOn hmap
  have hder : ∀ v ∈ Ioo (uIn/2) 0,
      HasDerivWithinAt (fun v => r (uIn,B0.b0Vchart n v))
        (partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v)) (Ioo (uIn/2) 0) v := by
    intro v hv
    have hmapD : MapsTo (fun v : ℝ => (uIn,v)) (Ioo (uIn/2) 0) (B0.b0D uIn) := by
      intro t ht
      exact ⟨le_rfl,by linarith [ht.1],ht.2⟩
    have hd := ((original.2.2.2.1 (uIn,v) (hmapD hv)).differentiableWithinAt
      (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivWithinAt
    have hl : HasDerivWithinAt (fun v : ℝ => (uIn,v)) ((0 : ℝ),1) (Ioo (uIn/2) 0) v :=
      (hasDerivWithinAt_const v (Ioo (uIn/2) 0) uIn).prodMk
        (hasDerivWithinAt_id v (Ioo (uIn/2) 0))
    exact hd.comp_hasDerivWithinAt v hl hmapD
  have hinc : StrictMonoOn (fun v => r (uIn,B0.b0Vchart n v)) (Icc (uIn/2) 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc
      (f' := fun v => partialV (B0.b0D uIn) (r ∘ B0.toUV n) (uIn,v))
    · simpa only [interior_Icc] using hder
    · intro v hv
      rw [interior_Icc] at hv
      have hp : (uIn,v) ∈ B0.b0D uIn := ⟨le_rfl,by linarith [hv.1],hv.2⟩
      linarith [(mono (uIn,v) hp).1]
  have hbase : |uIn|/4 ≤ r (uIn,B0.b0Vchart n (uIn/2)) := by
    have hb := (mono (uIn,uIn/2) ⟨le_rfl,by linarith,by linarith⟩).2
    rw [abs_of_neg huIn]
    dsimp only [B0.toUV] at hb
    linarith
  intro v hv
  have hlo := hinc.monotoneOn ⟨le_rfl,by linarith⟩ hv hv.1
  have hhi := hinc.monotoneOn hv ⟨by linarith,le_rfl⟩ hv.2
  exact ⟨hbase.trans hlo,by simpa only [hz] using hhi⟩

/-- Graph node RIIE1-BGREG (RIIE1-CLOSE §7; review C-BG).
This conditional route retains the complete conclusions of the five
background-component nodes B0-SOL, B0-MONO, B0-EXTPOS, B0-RPOS and
B0-DATA (BRANCH-ZERO L.386–479). These are supplied together by the
fixed B0-BG carrier. No quantitative IN41/IN51 projection is substituted
for that carrier. The radial datum is the actual source-defined inverse
pullback on the whole fixed cone. The conclusion includes physical
negative-cone containment and a positive epsilon-independent margin. -/
theorem riiE1BGREG_of_backgroundCarrier
    (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧
      ∀ (uIn V0 : ℝ), -U0 ≤ uIn → uIn < 0 → 0 < V0 →
      ∀ (Omega2 r phi : ℝ × ℝ → ℝ),
      ∀ (hB0SOL :
      IsDoubleNullSolution 3 L (B0.b0P n uIn V0) Omega2 r phi ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k L (B0.b0D uIn)
        (backgroundOriginalLapse n Omega2) (r ∘ B0.toUV n) (phi ∘ B0.toUV n)) ∧
      (∀ u ∈ Ico uIn 0,
        r (u,B0.b0VGamma n u) = 0 ∧
        hawkingMass L (B0.b0P n uIn V0) Omega2 r (u,B0.b0VGamma n u) = 0 ∧
        phi (u,B0.b0VGamma n u) = -(Elem.b0c n)*Real.log (-u) ∧
        partialV (B0.b0D uIn) (r ∘ B0.toUV n) (u,u) = 1/2))
    (hB0MONO : ∀ p ∈ B0.b0D uIn,
      partialV (B0.b0D uIn) (r ∘ B0.toUV n) p = 1/2+(|L|/2)*
        (∫ s in p.1..p.2, backgroundOriginalLapse n Omega2 (s,p.2)*
          r (B0.toUV n (s,p.2))) ∧
      1/2 ≤ partialV (B0.b0D uIn) (r ∘ B0.toUV n) p ∧
      (p.2-p.1)/2 ≤ r (B0.toUV n p))
    (hB0EXTPOS : ∀ p ∈ B0.regionExt uIn V0,
      ((n : ℝ)*4^(-2*(Elem.b0c n)^2)*|L|/((Elem.b0c n)^2+2)/4)*
        |p.1|^((Elem.b0c n)^2+2) ≤ partialV (B0.b0P n uIn V0) r p ∧
      0 < partialV (B0.b0P n uIn V0) r p)
    (hB0RPOS : ∀ p ∈ B0.b0P n uIn V0,
      p.2 ≠ B0.b0VGamma n p.1 → 0 < r p)
    (hB0DATA : ∀ Vflat ∈ Ioc 0 V0,
      ContDiffOn ℝ 3 (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,Vflat))) ∧
      derivWithin (backgroundConeData n uIn V0 r phi) (Icc 0 (r (uIn,Vflat))) 0 =
        Elem.b0c n/|uIn| ∧
      (Vflat < V0 → r (uIn,Vflat) ∈ Ioo 0 (r (uIn,V0)))),
    let J := Icc 0 (r (uIn,V0))
    let f := backgroundConeData n uIn V0 r phi
    ContDiffOn ℝ 3 f J ∧
    (∃ B > 0, ∀ i : ℕ, i ≤ 3 → ∀ rho ∈ J,
      |iteratedDerivWithin i f J rho| ≤ B) ∧
    (∀ i : ℕ, i ≤ 3 →
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc 0 (r (uIn,0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0)))) ∧
      Filter.Tendsto (iteratedDerivWithin i f J)
        (nhdsWithin (r (uIn,0)) (Icc (r (uIn,0)) (r (uIn,V0))))
        (nhds (iteratedDerivWithin i f J (r (uIn,0))))) ∧
    0 < r (uIn,0) ∧ r (uIn,0) < r (uIn,V0) ∧
    (∀ v ∈ Icc (uIn/2) 0,
      |uIn|/4 ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,0)) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1/16 →
      Icc (vCurve ((1-eps)*Elem.b0c n) L uIn)
        (vCurve ((1-eps)*Elem.b0c n) L (sourceConeCutoff eps)) ⊆ Icc (uIn/2) 0) ∧
    (∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d) ∧
    (∀ R W epsIn : ℝ, 0 ≤ R → 0 ≤ W → 0 < epsIn →
      ∃ epsStar > 0, epsStar ≤ epsIn ∧
        ∀ eps v rhoE : ℝ, 0 ≤ eps → eps ≤ epsStar → v ∈ Icc (uIn/2) 0 →
          |rhoE-r (uIn,B0.b0Vchart n v)| ≤ R*eps+W*eps^2 →
          rhoE ∈ J ∧ uIcc rhoE (r (uIn,B0.b0Vchart n v)) ⊆ J) := by
  obtain ⟨U0,hU0,hU01,hinterval⟩ := source_matching_interval_subset n hn L hL
  refine ⟨U0,hU0,hU01,?_⟩
  intro uIn V0 huLower huIn hV0 Omega2 r phi hB0SOL hB0MONO hB0EXTPOS hB0RPOS hB0DATA
  rcases hB0SOL with ⟨hsol,hsmooth,hcenter⟩
  have hdata := (hB0DATA V0 ⟨hV0,le_rfl⟩).1
  have hGamma : B0.b0VGamma n uIn < 0 := B0.b0Vchart_neg huIn
  have hzeroP : (uIn,(0 : ℝ)) ∈ B0.b0P n uIn V0 :=
    ⟨le_rfl,huIn,hGamma.le,hV0.le⟩
  have hrzero : 0 < r (uIn,0) := hB0RPOS (uIn,0) hzeroP (ne_of_gt hGamma)
  have hmap : MapsTo (fun V : ℝ => (uIn,V)) (Icc 0 V0) (B0.b0P n uIn V0) := by
    intro V hV
    exact ⟨le_rfl,huIn,hGamma.le.trans hV.1,hV.2⟩
  have hR := hsol.2.2.2.1
  have hslice : ContDiffOn ℝ 4 (fun V => r (uIn,V)) (Icc 0 V0) :=
    hR.comp (by fun_prop) hmap
  have hder : ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun V => r (uIn,V))
        (partialV (B0.b0P n uIn V0) r (uIn,V)) (Icc 0 V0) V := by
    intro V hV
    have hline : HasDerivWithinAt (fun V : ℝ => (uIn,V)) ((0 : ℝ),1) (Icc 0 V0) V :=
      (hasDerivWithinAt_const V (Icc 0 V0) uIn).prodMk (hasDerivWithinAt_id V (Icc 0 V0))
    exact ((hR (uIn,V) (hmap hV)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.comp_hasDerivWithinAt V hline hmap
  have hinc : StrictMonoOn (fun V => r (uIn,V)) (Icc 0 V0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 V0) hslice.continuousOn
      (fun V hV => (hder V (interior_subset hV)).mono interior_subset)
      (fun V hV => (hB0EXTPOS (uIn,V) ⟨le_rfl,huIn,(interior_subset hV).1,(interior_subset hV).2⟩).2)
  have hrlt := hinc ⟨le_rfl,hV0.le⟩ ⟨hV0.le,le_rfl⟩ hV0
  have hrend : 0 < r (uIn,V0) := hrzero.trans hrlt
  have hrange := background_physical_radius_range (by omega : 1 ≤ n) huIn hV0.le
    hsol (hsmooth 2 le_rfl) (fun p hp => (hB0MONO p hp).2)
  have hmargin : ∃ d > 0, ∀ v ∈ Icc (uIn/2) 0,
      d ≤ r (uIn,B0.b0Vchart n v) ∧
      r (uIn,B0.b0Vchart n v) ≤ r (uIn,V0)-d := by
    have hU : 0 < |uIn| := abs_pos.mpr huIn.ne
    refine ⟨min (|uIn|/4) (r (uIn,V0)-r (uIn,0)),
      lt_min (by positivity) (sub_pos.mpr hrlt),?_⟩
    intro v hv
    exact ⟨(min_le_left _ _).trans (hrange v hv).1,
      by linarith [(hrange v hv).2,min_le_right (|uIn|/4) (r (uIn,V0)-r (uIn,0))]⟩
  refine ⟨hdata,background_jet_bound hrend hdata,
    background_matching_jets hrend ⟨hrzero.le,hrlt.le⟩ hdata,
    hrzero,hrlt,hrange,hinterval uIn huLower huIn,hmargin,?_⟩
  intro R W epsIn hR hW hepsIn
  obtain ⟨d,hd,hmargin⟩ := hmargin
  refine ⟨min epsIn (min 1 (d/(2*(R+W+1)))),by positivity,min_le_left _ _,?_⟩
  intro eps v rhoE heps hepsStar hv herror
  obtain ⟨_,_,hEin,_,hsegment⟩ := radius_margin (a := 0) (b := r (uIn,V0)) hd hR hW heps hepsStar
    (by simpa only [zero_add] using hmargin v hv) herror
  exact ⟨hEin,hsegment⟩

end CriticalCollapse.RiiEps

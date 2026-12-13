module

public import CriticalCollapse.Proofs.RiEps.BondiInitialCone
public import CriticalCollapse.Proofs.RiEps.BondiFirst
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): simultaneous actual-image
BCL formulas and weighted conversion for the three fields, the three
scalar one-n conversions, and the radius-equation formula for gammabar.
This is the analytic conversion from the displayed radius rows. -/
theorem bondi_restricted_of_solution {D : Set (ℝ × ℝ)} {Lambda B : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hB : 0 ≤ B)
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hcompact : IsCompact D) (hclosure : D ⊆ closure (interior D))
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hP : ∀ p ∈ D, 1/4 ≤ partialV D r p)
    (hv : ∀ p ∈ D, 0 < |p.2|)
    (hrows : ∀ p ∈ D,
      |partialV D (partialV D r) p| ≤ B / |p.2| ∧
      |partialV D (partialV D (partialV D r)) p| ≤ B / |p.2|^2) :
    let g := fun q => O q / partialV D r q
    let bar := fun q => -2 * partialU D r q
    let chart := Gt36.bondiMap r
    let BE := chart '' D
    let inv := Function.invFunOn chart D
    let barB := fun q => bar (inv q)
    let phiB := fun q => phi (inv q)
    let nf := fun q => BondiConv2.bondiN BE (barB q) phiB q
    ∀ p ∈ D,
      (∀ f ∈ ({phi,g,bar} : Set (ℝ × ℝ → ℝ)),
        let F := fun q => f (inv q)
        let p1 := partialV D r p
        let p2 := partialV D (partialV D r) p
        let p3 := partialV D (partialV D (partialV D r)) p
        let f1 := partialV D f p
        let f2 := partialV D (partialV D f) p
        let f3 := partialV D (partialV D (partialV D f)) p
        F (chart p) = f p ∧
        partialV BE F (chart p) = f1 / p1 ∧
        partialV BE (partialV BE F) (chart p) = f2/p1^2-p2*f1/p1^3 ∧
        partialV BE (partialV BE (partialV BE F)) (chart p) =
          f3/p1^3-3*p2*f2/p1^4-p3*f1/p1^4+3*p2^2*f1/p1^5 ∧
        |partialV BE F (chart p)| ≤ 4*|f1| ∧
        |partialV BE (partialV BE F) (chart p)| ≤ 16*|f2|+64*|p2| *|f1| ∧
        |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
          64*|f3|+768*|p2| *|f2|+256*|p3| *|f1|+3072*|p2|^2*|f1| ∧
        (∀ M w : ℝ, 0 ≤ M → 0 ≤ w →
          |f1| ≤ M*w / |p.2| → |f2| ≤ M*w / |p.2|^2 → |f3| ≤ M*w / |p.2|^3 →
          |partialV BE F (chart p)| ≤ 4*M*w / |p.2| ∧
          |partialV BE (partialV BE F) (chart p)| ≤ (16+64*B)*M*w / |p.2|^2 ∧
          |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
            (64+1024*B+3072*B^2)*M*w / |p.2|^3)) ∧
      nf (chart p) = partialU D phi p ∧
      partialV BE nf (chart p) = partialV D (partialU D phi) p / partialV D r p ∧
      partialV BE (partialV BE nf) (chart p) =
        partialV D (partialV D (partialU D phi)) p/(partialV D r p)^2-
        partialV D (partialV D r) p*partialV D (partialU D phi) p/(partialV D r p)^3 ∧
      |partialV BE nf (chart p)| ≤ 4*|partialV D (partialU D phi) p| ∧
      |partialV BE (partialV BE nf) (chart p)| ≤
        16*|partialV D (partialV D (partialU D phi)) p|+
        64*|partialV D (partialV D r) p| *|partialV D (partialU D phi) p| ∧
      partialV BE barB (chart p) = -Lambda*g p*r p := by
  intro g bar chart BE inv barB phiB nf
  have hD := hs.2.1
  have hpos : ∀ p ∈ D, 0 < partialV D r p := fun p hp => by linarith only [hP p hp]
  have hr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hphi := hs.2.2.2.2.1
  have hg : ContDiffOn ℝ 3 g D :=
    hs.2.2.1.div (contDiffOn_partialV hs.2.2.2.1 hD) (fun p hp => (hpos p hp).ne')
  have hbar : ContDiffOn ℝ 3 bar D :=
    contDiffOn_const.mul (contDiffOn_partialU hs.2.2.2.1 hD)
  have hn := (bondi_oneN_on_compactImage hD hcompact hsections hr hphi hpos).2
  have hfirst := bondiFields_first_of_radiusEquation hD
    (hr.of_le (by norm_num)) (hphi.of_le (by norm_num)) (hg.of_le (by norm_num))
    (fun p hp => (hs.2.2.2.2.2.2 p hp).2.1) hcompact hclosure hsections hpos
  intro p hp
  refine ⟨?_,(hn p hp).1,(hn p hp).2.1,(hn p hp).2.2,?_,?_,?_⟩
  · intro f hf
    have hf3 : ContDiffOn ℝ 3 f D := by
      simp only [mem_insert_iff,mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl
      · exact hphi
      · exact hg
      · exact hbar
    obtain ⟨hv0,h1,h2,h3,hb1,hb2,hb3,hw⟩ :=
      (bcl_on_compactBondiImage hD hcompact hsections hr hf3 hP).2 p hp
    exact ⟨hv0,h1,h2,h3,hb1,hb2,hb3,fun M w hM hw0 =>
      hw B M w |p.2| (hv p hp) hB hM hw0 (hrows p hp).1 (hrows p hp).2⟩
  · rw [(hn p hp).2.1]
    exact (bcl_algebra (a := partialV D (partialU D phi) p)
      (b := 0) (d := 0) (h := 0) (j := 0) (hP p hp)).1
  · rw [(hn p hp).2.2]
    exact (bcl_algebra (a := partialV D (partialU D phi) p)
      (b := partialV D (partialV D (partialU D phi)) p)
      (d := 0) (h := partialV D (partialV D r) p) (j := 0) (hP p hp)).2.1
  · exact (hfirst.2.2.2.2.2 p hp).2.2.2.2.2.2

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): the restricted
actual-image conversion and the initial-cone estimate hold together
under the intrinsic numerical radius and scalar rows. The initial-cone
constant is selected before c, epsilon, and the fields. This is the
conversion from those rows, whose source supplier remains to be proved. -/
theorem rieBC3_restricted_from_intrinsicRows {n : ℕ} {Lambda B : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (hB : 0 ≤ B) :
    ∃ uA ∈ Ioc (0 : ℝ) (1/2),
    ∀ uIn ∈ Ico (-uA) (0 : ℝ), ∃ Cin > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (Elem.eps1 uIn)),
    let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
    ∀ O r phi : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Lambda D O r phi →
    HasCenterData D (phiCenterLog (NCData.cEps c eps)) O r phi →
    (∀ q ∈ D, 1/4 ≤ partialV D r q) →
    (∀ q ∈ D,
      |partialV D phi q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2)) ∧
      |partialV D (partialV D phi) q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(3:ℝ)/2)) ∧
      |partialV D (partialV D (partialV D phi)) q| ≤
        B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(5:ℝ)/2)) ∧
      |partialV D (partialV D r) q| ≤ B / |q.2| ∧
      |partialV D (partialV D (partialV D r)) q| ≤ B / |q.2|^2) →
    let g := fun q => O q / partialV D r q
    let bar := fun q => -2 * partialU D r q
    let chart := Gt36.bondiMap r
    let BE := chart '' D
    let inv := Function.invFunOn chart D
    let barB := fun q => bar (inv q)
    let phiB := fun q => phi (inv q)
    let nf := fun q => BondiConv2.bondiN BE (barB q) phiB q
    (∀ p ∈ D,
      (∀ f ∈ ({phi,g,bar} : Set (ℝ × ℝ → ℝ)),
        let F := fun q => f (inv q)
        let p1 := partialV D r p
        let p2 := partialV D (partialV D r) p
        let p3 := partialV D (partialV D (partialV D r)) p
        let f1 := partialV D f p
        let f2 := partialV D (partialV D f) p
        let f3 := partialV D (partialV D (partialV D f)) p
        F (chart p) = f p ∧
        partialV BE F (chart p) = f1 / p1 ∧
        partialV BE (partialV BE F) (chart p) = f2/p1^2-p2*f1/p1^3 ∧
        partialV BE (partialV BE (partialV BE F)) (chart p) =
          f3/p1^3-3*p2*f2/p1^4-p3*f1/p1^4+3*p2^2*f1/p1^5 ∧
        |partialV BE F (chart p)| ≤ 4*|f1| ∧
        |partialV BE (partialV BE F) (chart p)| ≤ 16*|f2|+64*|p2| *|f1| ∧
        |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
          64*|f3|+768*|p2| *|f2|+256*|p3| *|f1|+3072*|p2|^2*|f1| ∧
        (∀ M w : ℝ, 0 ≤ M → 0 ≤ w →
          |f1| ≤ M*w / |p.2| → |f2| ≤ M*w / |p.2|^2 → |f3| ≤ M*w / |p.2|^3 →
          |partialV BE F (chart p)| ≤ 4*M*w / |p.2| ∧
          |partialV BE (partialV BE F) (chart p)| ≤ (16+64*B)*M*w / |p.2|^2 ∧
          |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
            (64+1024*B+3072*B^2)*M*w / |p.2|^3)) ∧
      nf (chart p) = partialU D phi p ∧
      partialV BE nf (chart p) = partialV D (partialU D phi) p / partialV D r p ∧
      partialV BE (partialV BE nf) (chart p) =
        partialV D (partialV D (partialU D phi)) p/(partialV D r p)^2-
        partialV D (partialV D r) p*partialV D (partialU D phi) p/(partialV D r p)^3 ∧
      |partialV BE nf (chart p)| ≤ 4*|partialV D (partialU D phi) p| ∧
      |partialV BE (partialV BE nf) (chart p)| ≤
        16*|partialV D (partialV D (partialU D phi)) p|+
        64*|partialV D (partialV D r) p| *|partialV D (partialU D phi) p| ∧
      partialV BE barB (chart p) = -Lambda*g p*r p ) ∧
    (∀ p ∈ D, p.1 = uIn → ∀ k : ℕ, k ≤ 3 →
      |((partialV BE)^[k]) phiB (chart p)| ≤ Cin) := by
  obtain ⟨uA,huA,Horder⟩ := epsilonRegion_uniform_order hn hLambda
  refine ⟨uA,huA,?_⟩
  intro uIn huIn
  have huIn1 : -1 ≤ uIn := by linarith only [huIn.1,huA.2]
  obtain ⟨Cin,hCin,Hin⟩ := rieBC3_initialCone_from_intrinsicRows hn hLambda B hB uIn huIn.2 huIn1
  refine ⟨Cin,hCin,?_⟩
  intro c hc eps heps D O r phi hs hd hP hrows g bar chart BE inv barB phiB nf
  have he16 : eps ≤ 1/16 := (heps.2.trans_le (min_le_left _ _)).le
  have hclosure := (Horder c hc uIn huIn eps heps).2.2
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (Elem.uEps eps) c Lambda eps
  have hV : ∀ p ∈ D, 0 < |p.2| := by
    intro p hp
    have hu : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg heps.1)
    have hcoef : 0 < NCData.curveCoeffEps c Lambda eps := by
      unfold NCData.curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
    have hcurve : NCData.vCurveEps c Lambda eps p.1 =
        -(NCData.curveCoeffEps c Lambda eps *
          |p.1|^((1+NCData.alphaEps c eps / (NCData.cEps c eps)^2) : ℝ)) := by
      unfold NCData.vCurveEps NCData.curveCoeffEps
      ring
    have hv : p.2 < 0 := hp.2.2.2.trans_lt (by
      rw [hcurve]
      exact neg_neg_of_pos (mul_pos hcoef (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)))
    exact abs_pos.mpr hv.ne
  refine ⟨bondi_restricted_of_solution hB hs hcompact hclosure hsections hP hV
    (fun p hp => (hrows p hp).2.2.2),?_⟩
  intro p hp hup k hk
  have hpt : (uIn,p.2) = p := Prod.ext hup.symm rfl
  obtain ⟨a,b,d,e⟩ := Hin c hc eps ⟨heps.1,he16⟩ O r phi hs hd hP hrows p.2
    (by rwa [hpt])
  rw [hpt] at a b d e
  interval_cases k
  · exact a
  · exact b
  · exact d
  · exact e

end CriticalCollapse.RiEps

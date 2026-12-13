module

public import CriticalCollapse.Proofs.RiEps.BondiFullSourceCompletion
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): all clauses of
the unrestricted Bondi conclusion hold simultaneously on the actual
epsilon image, including both sharp missing second-radial/one-n rows.
The common constant and intrinsic cone threshold precede c, cone,
epsilon and fields. Geometric radius gains, source-coefficient jets,
all inverse transfers and coordinate corrections follow internally.
Only primitive numerical source rows remain to be instantiated from
the complete named suppliers; no full-node promotion is claimed. -/
theorem epsilonBondiFullC3_from_primitiveRows {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∃ uA ∈ Ioc (0:ℝ) (1/2), ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uA) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (Elem.eps1 uIn)),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
      ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda D O r phi →
      (∀ p ∈ D, 1/4 ≤ partialV D r p) →
      (∀ p ∈ D, 0 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 3/4) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let gammaB := fun q => O (inv q)/partialV D r (inv q)
      let barB := fun q => -2*partialU D r (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      (∀ p ∈ D,
        |partialV D (partialV D r) p| ≤ B/|p.2| ∧
        |partialV D (partialV D (partialV D r)) p| ≤ B/|p.2|^2 ∧
        ∀ f ∈ ({phi, (fun q => O q/partialV D r q),
            (fun q => -2*partialU D r q)} : Set (ℝ × ℝ → ℝ)),
          |f p| ≤ B*|p.1|^(-3:ℝ)*|p.1/p.2|^(c^2+3) ∧
          ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
            |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
              B*(|p.1|^(-(j:ℝ))*|p.1/p.2|^(c^2+(j:ℝ)))/|p.2|^a) →
      (∀ p ∈ D,
        let U := |p.1|
        let V := |p.2|
        let X := |p.1/p.2|
        let G := fun q => O q/partialV D r q
        |G p| ≤ B*X^(c^2) ∧
        |partialU D G p| ≤ B*X^(c^2)/U ∧
        |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) ∧
        |partialU D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U ∧
        |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V ∧
        |partialV D (partialV D (partialV D phi)) p| ≤
          B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 ∧
        |partialV D (partialU D (partialV D phi)) p| ≤
          B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) ∧
        |partialU D (partialV D r) p| ≤ B*r p*X^(c^2) ∧
        |partialV D (partialU D (partialV D r)) p| ≤ B*X^(c^2+1) ∧
        |partialU D (partialU D r) p| ≤ B*U ∧
        |partialU D (partialU D (partialV D r)) p| ≤ B*X^(c^2) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ B*X^(c^2)/V) →
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      (∀ p ∈ D,
        |partialV BE (partialV BE (N gammaB)) (chart p)| ≤
          C*|p.1/p.2|^(c^2)/(|p.1| * |p.2|^2) ∧
        |partialV BE (partialV BE (N barB)) (chart p)| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
        ∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9)) := by
  obtain ⟨M,hM,Hgeo⟩ := epsilonRegion_uniform_productScales hn hLambda
  obtain ⟨C,hC,H⟩ := bondiFullC3_from_primitiveRows B M hB hM.le
  obtain ⟨uA,huA,Horder⟩ := epsilonRegion_uniform_order hn hLambda
  refine ⟨C,hC,uA,huA,?_⟩
  intro c hc uIn huIn eps heps D O r phi hs hP hQ chart BE inv phiB gammaB barB N hsource hprimitive
  have hclosure : D ⊆ closure (interior D) := (Horder c hc uIn huIn eps heps).2.2
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (Elem.uEps eps) c Lambda eps
  have hPpos : ∀ q ∈ D, 0 < partialV D r q := by
    intro q hq
    linarith only [hP q hq]
  have hreg := bondiC3_orderedRegularity_of_solution hs hcompact hsections hPpos
  refine ⟨?_,?_⟩
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hreg.2.2.1
    · exact hreg.2.2.2.1
    · exact hreg.2.2.2.2.1
  · intro p hp
    have hu : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg heps.1)
    have hU : 0 < |p.1| := abs_pos.mpr hu.ne
    have huIn1 : -1 ≤ uIn := by linarith only [huIn.1,huA.2]
    have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [hp.1,huIn1]
    have hLam : 0 < |Lambda| := abs_pos.mpr hLambda.ne
    have hv : p.2 < 0 := hp.2.2.2.trans_lt (by
      have hcurve : NCData.vCurveEps c Lambda eps p.1 =
          -(NCData.curveCoeffEps c Lambda eps*
            |p.1|^(1+NCData.alphaEps c eps/(NCData.cEps c eps)^2)) := by
        unfold NCData.vCurveEps NCData.curveCoeffEps
        ring
      have hcoef : 0 < NCData.curveCoeffEps c Lambda eps := by
        unfold NCData.curveCoeffEps
        exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) _)
          (Real.rpow_pos_of_pos hLam _)
      rw [hcurve]
      exact neg_neg_of_pos (by positivity))
    have hV : 0 < |p.2| := abs_pos.mpr hv.ne
    have hX : 1 ≤ |p.1/p.2| := by
      rw [abs_div]
      apply (one_le_div hV).2
      rw [abs_of_neg hu,abs_of_neg hv]
      exact neg_le_neg hp.2.2.1
    obtain ⟨hh,hj,hrows⟩ := hsource p hp
    obtain ⟨hr0,hrU,hQp⟩ := hQ p hp
    obtain ⟨hg,hgu,ha,hb,hc2,hd,he,hk,hell,hruu,hruuv,hruuvv⟩ := hprimitive p hp
    have hXV : |p.1/p.2| = |p.1|/|p.2| := abs_div _ _
    have he16 : eps ≤ 1/16 := (heps.2.trans_le (min_le_left _ _)).le
    have Hg := Hgeo c hc uIn huIn1 eps ⟨heps.1,he16⟩ p hp (r p) hr0 hrU
    have HR := H hs hcompact hclosure hsections hP p hp hU hU1 hV hX hXV (sq_nonneg c)
      hr0 hrU hQp Hg.2.2.1 Hg.2.2.2.1 hh hj hg hgu ha hb hc2 hd he hk hell
      hruu hruuv hruuvv hrows
    exact HR.2

end CriticalCollapse.RiEps

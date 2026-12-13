module

public import CriticalCollapse.Proofs.Bnc04d.Radius
public import CriticalCollapse.Proofs.Bnc04b.PowerTransport

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- Characteristic parametrization from the prescribed edge toward p,
. `true` is the vertical row; `false` the horizontal row. -/
def characteristicPoint (uEdge : ℝ) (vertical : Bool) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if vertical then (p.1,uEdge+t) else (uEdge-t,p.2)

/-- Length of the edge-to-p characteristic in. -/
def characteristicLength (uEdge : ℝ) (vertical : Bool) (p : ℝ × ℝ) : ℝ :=
  if vertical then p.2-uEdge else uEdge-p.1

/-- Derivative of the radius in the characteristic parameter,. It is b_tilde for vertical rows and a_tilde for horizontal rows. -/
noncomputable def characteristicDerivative (uEdge η : ℝ) (vertical : Bool)
    (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  if vertical then partialV (bncQuadrant uEdge η) r (characteristicPoint uEdge vertical p t)
  else -partialU (bncQuadrant uEdge η) r (characteristicPoint uEdge vertical p t)

/-- Cross-characteristic coefficient in the positive source row kernel,
: a_tilde vertically and b_tilde horizontally. -/
noncomputable def characteristicCoefficient (uEdge η : ℝ) (vertical : Bool)
    (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  if vertical then -partialU (bncQuadrant uEdge η) r (characteristicPoint uEdge vertical p t)
  else partialV (bncQuadrant uEdge η) r (characteristicPoint uEdge vertical p t)

/-- Graph node BNC09-04: every characteristic
length is nonnegative on the closed quadrant. -/
theorem bnc0904_characteristicLength_nonneg {uEdge η : ℝ} (vertical : Bool)
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) :
    0 ≤ characteristicLength uEdge vertical p := by
  cases vertical <;> simp only [characteristicLength,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith [hp.1.2,hp.2.1]

/-- Graph node BNC09-04: the complete closed
characteristic remains inside Q. -/
theorem bnc0904_characteristicPoint_mem {uEdge η : ℝ} (vertical : Bool)
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Icc 0 (characteristicLength uEdge vertical p)) :
    characteristicPoint uEdge vertical p t ∈ bncQuadrant uEdge η := by
  cases vertical <;> simp only [characteristicPoint,characteristicLength,Bool.false_eq_true,
    ite_false,ite_true] at ht ⊢
  · exact ⟨⟨by linarith [ht.2,hp.1.1],by linarith [ht.1]⟩,hp.2⟩
  · exact ⟨hp.1,⟨by linarith [ht.1],by linarith [ht.2,hp.2.2]⟩⟩

/-- Graph node BNC09-04: the open characteristic
avoids c even on either punctured axis. -/
theorem bnc0904_characteristicPoint_punctured {uEdge η : ℝ} (vertical : Bool)
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge vertical p)) :
    characteristicPoint uEdge vertical p t ∈ bncPuncturedQuadrant uEdge η := by
  refine ⟨bnc0904_characteristicPoint_mem vertical hp (Ioo_subset_Icc_self ht),?_⟩
  intro he
  cases vertical
  · have hx := congrArg Prod.fst he
    change uEdge-t = uEdge at hx
    linarith [ht.1]
  · have hy := congrArg Prod.snd he
    change uEdge+t = uEdge at hy
    linarith [ht.1]

/-- Graph node BNC09-04: actual derivative of the
characteristic radius, derived from the frozen within-domain derivatives. -/
theorem bnc0904_characteristicRadius_derivative {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge vertical p)) :
    HasDerivAt (fun s => r (characteristicPoint uEdge vertical p s))
      (characteristicDerivative uEdge η vertical r p t) t := by
  have hmem := bnc0904_characteristicPoint_mem vertical hp (Ioo_subset_Icc_self ht)
  cases vertical
  · simp only [characteristicPoint,characteristicLength,characteristicDerivative,
      Bool.false_eq_true,ite_false] at ht hmem ⊢
    have hinner := (hasDerivAt_const t uEdge).sub (hasDerivAt_id t)
    have hout := (bnc0904_radius_sliceU g hmem.1 hp.2).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.2,hp.1.1]) (by linarith [ht.1]))
    convert hout.comp t hinner using 1 <;> first | rfl | ring
  · simp only [characteristicPoint,characteristicLength,characteristicDerivative,ite_true] at ht hmem ⊢
    have hinner := (hasDerivAt_const t uEdge).add (hasDerivAt_id t)
    have hout := (bnc0904_radius_sliceV g hp.1 hmem.2).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2,hp.2.2]))
    convert hout.comp t hinner using 1 <;> first | rfl | ring

/-- Graph node BNC09-04: both characteristic
coefficients and radius derivatives obey the original common slope bounds. -/
theorem bnc0904_characteristic_slopes {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Icc 0 (characteristicLength uEdge vertical p)) :
    m ≤ characteristicDerivative uEdge η vertical r p t ∧
    characteristicDerivative uEdge η vertical r p t ≤ M ∧
    m ≤ characteristicCoefficient uEdge η vertical r p t ∧
    characteristicCoefficient uEdge η vertical r p t ≤ M := by
  have hs := g.slopes _ (bnc0904_characteristicPoint_mem vertical hp ht)
  cases vertical
  · exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩
  · exact ⟨hs.2.2.1,hs.2.2.2,hs.1,hs.2.1⟩

/-- Graph node BNC09-04: the coefficient ratio
bound needed by every one-step characteristic estimate is derived from
m,M, rather than assumed as an analytic operator bound. -/
theorem bnc0904_characteristic_ratio {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Icc 0 (characteristicLength uEdge vertical p)) :
    0 ≤ characteristicCoefficient uEdge η vertical r p t ∧
    characteristicCoefficient uEdge η vertical r p t ≤
      (M/m)*characteristicDerivative uEdge η vertical r p t := by
  obtain ⟨hd,_,ha,hA⟩ := bnc0904_characteristic_slopes g vertical hp ht
  have hM : 0 ≤ M := g.lower_pos.le.trans (ha.trans hA)
  refine ⟨g.lower_pos.le.trans ha,hA.trans ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ g.lower_pos]
  exact mul_le_mul_of_nonneg_left hd hM

/-- Graph node BNC09-04: characteristic radius
and cross-coefficient continuity follows from closed-domain C3 geometry. -/
theorem bnc0904_characteristic_continuous {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) :
    ContinuousOn (fun t => r (characteristicPoint uEdge vertical p t))
      (Icc 0 (characteristicLength uEdge vertical p)) ∧
    ContinuousOn (characteristicCoefficient uEdge η vertical r p)
      (Icc 0 (characteristicLength uEdge vertical p)) := by
  have hc : Continuous (characteristicPoint uEdge vertical p) := by
    cases vertical
    · change Continuous (fun t : ℝ => (uEdge-t,p.2))
      fun_prop
    · change Continuous (fun t : ℝ => (p.1,uEdge+t))
      fun_prop
  have hm : MapsTo (characteristicPoint uEdge vertical p)
      (Icc 0 (characteristicLength uEdge vertical p)) (bncQuadrant uEdge η) :=
    fun t ht => bnc0904_characteristicPoint_mem vertical hp ht
  have hD := (bnc0904_closed_calculus uEdge hη).1
  refine ⟨g.regular.continuousOn.comp hc.continuousOn hm,?_⟩
  cases vertical
  · exact (DoubleNull.contDiffOn_partialV (n := 2) g.regular hD).continuousOn.comp hc.continuousOn hm
  · exact (DoubleNull.contDiffOn_partialU (n := 2) g.regular hD).continuousOn.neg.comp hc.continuousOn hm

/-- Graph node BNC09-04: every source transport
row has the one-step bound lambda*(M/m)/q, derived from actual geometry.
This includes the zero-length rows and corner-reaching rows. -/
theorem bnc0904_characteristic_row_bound {uEdge η m M q lambda S : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η)
    (hq : 0 < q) (hlambda : 0 ≤ lambda) (hS : 0 ≤ S) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict
      (Ioo 0 (characteristicLength uEdge vertical p))))
    (hb : ∀ t ∈ Ioo 0 (characteristicLength uEdge vertical p), |f t| ≤ S) :
    IntervalIntegrable (fun t =>
      (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
      (r (characteristicPoint uEdge vertical p t))^(q/2-1)*f t)
      volume 0 (characteristicLength uEdge vertical p) ∧
    |(∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
      (r (characteristicPoint uEdge vertical p t))^(q/2-1)*f t)/(r p)^(q/2)| ≤
      (lambda*(M/m)/q)*S := by
  obtain ⟨hcR,hcA⟩ := bnc0904_characteristic_continuous hη g vertical hp.1
  have hM : 0 ≤ M := g.lower_pos.le.trans ((g.slopes p hp.1).1.trans (g.slopes p hp.1).2.1)
  have hρ : 0 ≤ M/m := div_nonneg hM g.lower_pos.le
  have hend : characteristicPoint uEdge vertical p (characteristicLength uEdge vertical p) = p := by
    cases vertical <;> simp [characteristicPoint,characteristicLength]
  have hstart : 0 ≤ r (characteristicPoint uEdge vertical p 0) := by
    have hm := bnc0904_characteristicPoint_mem vertical hp.1
      (show (0:ℝ) ∈ Icc 0 (characteristicLength uEdge vertical p) from
        ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical hp.1⟩)
    have hb := (bnc0904_radius_comparison g hm).1
    have hg : 0 ≤ (characteristicPoint uEdge vertical p 0).2-
        (characteristicPoint uEdge vertical p 0).1 := by linarith [hm.1.2,hm.2.1]
    exact (mul_nonneg g.lower_pos.le hg).trans hb
  have result := bnc0904_measurable_powerTransport_bound
    (bnc0904_characteristicLength_nonneg vertical hp.1)
    (show 0 < q/2 by linarith) (div_nonneg (mul_nonneg hlambda hρ) hq.le) hS
    hcR (fun t ht => bnc0904_characteristicRadius_derivative g vertical hp.1 ht)
    (fun t ht => bnc0904_radius_positive g (bnc0904_characteristicPoint_punctured vertical hp.1 ht))
    hstart (by rw [hend]; exact bnc0904_radius_positive g hp)
    (fun t ht => g.lower_pos.le.trans (bnc0904_characteristic_slopes g vertical hp.1 (Ioo_subset_Icc_self ht)).1)
    ((continuousOn_const.mul (hcA.mono Ioo_subset_Icc_self)).div_const 2) hf
    (by
      intro t ht
      have hr := bnc0904_characteristic_ratio g vertical hp.1 (Ioo_subset_Icc_self ht)
      refine ⟨div_nonneg (mul_nonneg hlambda hr.1) (by norm_num),?_⟩
      calc
        lambda*characteristicCoefficient uEdge η vertical r p t/2 ≤
          lambda*((M/m)*characteristicDerivative uEdge η vertical r p t)/2 := by gcongr; exact hr.2
        _ = (lambda*(M/m)/q)*(q/2)*characteristicDerivative uEdge η vertical r p t := by field_simp) hb
  simpa only [hend,Pi.mul_apply] using result

end CriticalCollapse.Bnc04d

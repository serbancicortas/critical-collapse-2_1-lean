module

public import Mathlib
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.RiiX2.Curve

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory

/-- The matching curve V_C(u)=-K|u|^β in the negative u chart,
arXiv v1 L.1477–1482 and RII-MAIN-GAPS §7.1. The source parameters have
K>0 and β=2-alpha in (0,1). -/
noncomputable def energyCurve (K β x : ℝ) : ℝ := -K * (-x) ^ β

/-- The inverse matching curve u_C(V), obtained from arXiv v1 L.1477–1482.
Only negative V and positive K,β are used. -/
noncomputable def energyInverse (K β y : ℝ) : ℝ := -((-y) / K) ^ (1 / β)

/-- The source integration domain, arXiv v1 L.1553–1555, in the equivalent
implicit form {u<=u'<=0, V_C(u')<=V'<=V}. For V<0, its inequalities
force u'<0 and u'<=u_C(V); the u_in clause follows from u>=u_in. -/
def energyDomain (K β u V : ℝ) : Set (ℝ × ℝ) :=
  {p | u ≤ p.1 ∧ p.1 ≤ 0 ∧ energyCurve K β p.1 ≤ p.2 ∧ p.2 ≤ V}

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1553–1555):
the inverse matching curve is negative. -/
theorem energyInverse_neg {K β V : ℝ} (hK : 0 < K) (hV : V < 0) :
    energyInverse K β V < 0 := by
  unfold energyInverse
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hK) _)

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1555): the curve and its
inverse compose to the identity on the negative coordinate axis. -/
theorem energyCurve_inverse {K β V : ℝ} (hK : 0 < K) (hβ : 0 < β) (hV : V ≤ 0) :
    energyCurve K β (energyInverse K β V) = V := by
  unfold energyCurve energyInverse
  rw [neg_neg, one_div, Real.rpow_inv_rpow (div_nonneg (neg_nonneg.mpr hV) hK.le) hβ.ne']
  field_simp

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1555): strict monotonicity
of the matching curve for u<=0. -/
theorem energyCurve_strictMono {K β : ℝ} (hK : 0 < K) (hβ : 0 < β) :
    StrictMonoOn (energyCurve K β) (Iic 0) := by
  intro x hx y hy hxy
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  have hp := Real.rpow_lt_rpow (by linarith : 0 ≤ -y) (by linarith : -y < -x) hβ
  dsimp [energyCurve]
  nlinarith

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1555): equivalence of
the two descriptions of the source curvilinear triangle. -/
theorem energyCurve_le_iff {K β x V : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hx : x ≤ 0) (hV : V < 0) :
    energyCurve K β x ≤ V ↔ x ≤ energyInverse K β V := by
  calc
    energyCurve K β x ≤ V ↔ energyCurve K β x ≤ energyCurve K β (energyInverse K β V) := by
      rw [energyCurve_inverse hK hβ hV.le]
    _ ↔ x ≤ energyInverse K β V :=
      (energyCurve_strictMono hK hβ).le_iff_le hx (energyInverse_neg (β := β) hK hV).le

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1553): convexity of the
source domain follows from concavity of x^β on x>=0. -/
theorem energyDomain_convex {K β u V : ℝ} (hK : 0 < K)
    (hβ : 0 < β) (hβ1 : β ≤ 1) : Convex ℝ (energyDomain K β u V) := by
  intro p hp q hq a b ha hb hab
  have hp0 : 0 ≤ -p.1 := by linarith [hp.2.1]
  have hq0 : 0 ≤ -q.1 := by linarith [hq.2.1]
  have hc := (Real.concaveOn_rpow hβ.le hβ1).2 hp0 hq0 ha hb hab
  change a * (-p.1) ^ β + b * (-q.1) ^ β ≤ (a * (-p.1) + b * (-q.1)) ^ β at hc
  change u ≤ a*p.1+b*q.1 ∧ a*p.1+b*q.1 ≤ 0 ∧
    -K * (-(a*p.1+b*q.1)) ^ β ≤ a*p.2+b*q.2 ∧ a*p.2+b*q.2 ≤ V
  have he : -(a*p.1+b*q.1) = a*(-p.1)+b*(-q.1) := by ring
  rw [he]
  have hpa := mul_le_mul_of_nonneg_left hp.2.2.1 ha
  have hqb := mul_le_mul_of_nonneg_left hq.2.2.1 hb
  have hu1 := mul_le_mul_of_nonneg_left hp.1 ha
  have hu2 := mul_le_mul_of_nonneg_left hq.1 hb
  have hv1 := mul_le_mul_of_nonneg_left hp.2.2.2 ha
  have hv2 := mul_le_mul_of_nonneg_left hq.2.2.2 hb
  dsimp [energyCurve] at hpa hqb
  have hcu : a*u+b*u = u := by rw [← add_mul,hab,one_mul]
  have hcv : a*V+b*V = V := by rw [← add_mul,hab,one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hp.2.1,
      mul_nonpos_of_nonneg_of_nonpos hb hq.2.1]
  · nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hc)]
  · linarith

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration (arXiv v1 L.1553): the nondegenerate
source triangle has a nonempty interior, including when its vertex
lies on the initial u edge. -/
theorem energyDomain_interior_nonempty {K β u V : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hu : u < 0) (hV : V < 0)
    (hwidth : energyCurve K β u < V) :
    (interior (energyDomain K β u V)).Nonempty := by
  let s := energyInverse K β V
  have hs : s < 0 := energyInverse_neg hK hV
  have hus : u < s := by
    apply lt_of_not_ge
    intro hsu
    have hm := (energyCurve_strictMono hK hβ).monotoneOn hs.le hu.le hsu
    rw [energyCurve_inverse hK hβ hV.le] at hm
    linarith
  let x := (u+s)/2
  have hux : u < x := by dsimp [x]; linarith
  have hxs : x < s := by dsimp [x]; linarith
  have hx0 : x < 0 := hxs.trans hs
  have hxV : energyCurve K β x < V := by
    have h := energyCurve_strictMono hK hβ hx0.le hs.le hxs
    rwa [energyCurve_inverse hK hβ hV.le] at h
  let y := (energyCurve K β x+V)/2
  have hcy : energyCurve K β x < y := by dsimp [y]; linarith
  have hyV : y < V := by dsimp [y]; linarith
  let O : Set (ℝ × ℝ) :=
    {p | u < p.1 ∧ p.1 < 0 ∧ energyCurve K β p.1 < p.2 ∧ p.2 < V}
  have hc : Continuous (fun p : ℝ × ℝ => energyCurve K β p.1) := by
    exact continuous_const.mul
      ((Real.continuous_rpow_const hβ.le).comp continuous_fst.neg)
  have ho : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hc continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
  have hsub : O ⊆ energyDomain K β u V :=
    fun p hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  exact ⟨(x,y), (interior_maximal hsub ho) ⟨hux,hx0,hcy,hyV⟩⟩

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration ( Q5, arXiv v1 L.1553–1555):
the concrete source triangle has unique derivatives, is contained in
the closure of its interior, and stays strictly in u<0. -/
theorem energyDomain_calculus {K β u V : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hβ1 : β ≤ 1) (hu : u < 0) (hV : V < 0)
    (hwidth : energyCurve K β u < V) :
    UniqueDiffOn ℝ (energyDomain K β u V) ∧
      energyDomain K β u V ⊆ closure (interior (energyDomain K β u V)) ∧
      (∀ p ∈ energyDomain K β u V, p.1 < 0) := by
  have hc := energyDomain_convex hK hβ hβ1 (u := u) (V := V)
  have hi := energyDomain_interior_nonempty hK hβ hu hV hwidth
  refine ⟨uniqueDiffOn_convex hc hi, ?_, ?_⟩
  · rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  · intro p hp
    exact ((energyCurve_le_iff hK hβ hp.2.1 hV).1
      (hp.2.2.1.trans hp.2.2.2)).trans_lt (energyInverse_neg hK hV)

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-dV-and-integration
(arXiv v1 L.1555, second iterated description): every horizontal segment
used by the integrated dV identity lies in the concrete source triangle. -/
theorem energyDomain_horizontal {K β u V : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hu : u < 0) (hV : V < 0)
    (hwidth : energyCurve K β u ≤ V) :
    ∀ y ∈ uIcc (energyCurve K β u) V,
      ∀ x ∈ uIcc u (energyInverse K β y), (x,y) ∈ energyDomain K β u V := by
  intro y hy
  rw [uIcc_of_le hwidth] at hy
  have hy0 : y < 0 := hy.2.trans_lt hV
  have hux : u ≤ energyInverse K β y := (energyCurve_le_iff hK hβ hu.le hy0).1 hy.1
  intro x hx
  rw [uIcc_of_le hux] at hx
  have hx0 : x < 0 := hx.2.trans_lt (energyInverse_neg hK hy0)
  exact ⟨hx.1,hx0.le,(energyCurve_le_iff hK hβ hx0.le hy0).2 hx.2,hy.2⟩

/-- Graph node P:energy-estimates-ii-proposition#energy-identity-du-and-integration
(arXiv v1 L.1555, first iterated description): every vertical segment
used by the integrated du identity lies in the concrete source triangle. -/
theorem energyDomain_vertical {K β u V : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hu : u < 0) (hV : V < 0)
    (hwidth : energyCurve K β u ≤ V) :
    ∀ x ∈ uIcc u (energyInverse K β V),
      ∀ y ∈ uIcc (energyCurve K β x) V, (x,y) ∈ energyDomain K β u V := by
  have hus : u ≤ energyInverse K β V := (energyCurve_le_iff hK hβ hu.le hV).1 hwidth
  intro x hx
  rw [uIcc_of_le hus] at hx
  have hx0 : x < 0 := hx.2.trans_lt (energyInverse_neg hK hV)
  have hwx : energyCurve K β x ≤ V := (energyCurve_le_iff hK hβ hx0.le hV).2 hx.2
  intro y hy
  rw [uIcc_of_le hwx] at hy
  exact ⟨hx.1,hx0.le,hy.1,hy.2⟩

/-- Graph nodes energy-identity-dV-and-integration and
energy-identity-du-and-integration ( Q5): at a vertex on C,
the inverse endpoint is u and both outer integration intervals collapse. -/
theorem energyDomain_degenerate {K β u V : ℝ}
    (hK : 0 < K) (hβ : 0 < β) (hu : u < 0) (hV : V < 0)
    (hwidth : energyCurve K β u = V) :
    energyInverse K β V = u ∧ energyDomain K β u V = {(u,V)} := by
  have hs : energyInverse K β V < 0 := energyInverse_neg hK hV
  have he : energyInverse K β V = u :=
    (energyCurve_strictMono hK hβ).injOn hs.le hu.le
      ((energyCurve_inverse hK hβ hV.le).trans hwidth.symm)
  refine ⟨he,?_⟩
  ext p
  simp only [mem_singleton_iff]
  constructor
  · intro hp
    have hp1 : p.1 = u := le_antisymm
      (by have h := (energyCurve_le_iff hK hβ hp.2.1 hV).1
            (hp.2.2.1.trans hp.2.2.2); rwa [he] at h) hp.1
    have hp2 : p.2 = V := by
      have h := hp.2.2.1
      rw [hp1,hwidth] at h
      exact le_antisymm hp.2.2.2 h
    exact Prod.ext hp1 hp2
  · rintro rfl
    exact ⟨le_rfl,hu.le,hwidth.le,le_rfl⟩

end CriticalCollapse.Rii153

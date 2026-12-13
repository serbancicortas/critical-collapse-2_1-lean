module

public import CriticalCollapse.Proofs.RrChainA.AnomalyUpper
public import CriticalCollapse.Proofs.Rij276.RadiusIntegrals
public import CriticalCollapse.Proofs.Ria279.OwnerCalculusSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GarfExact Ri211 Riabc272 Ria279 Rij276 DoubleNull

/-- Graph node RR-F1-H, H-low ( L37–42):
the explicit Garfinkle logarithmic lapse derivative has a positive lower
bound proportional to distance from the centre, including its zero there. -/
theorem rrF1H_garfinkleLogLower {c : ℝ} (hc : 3/4 ≤ c^2)
    {p : ℝ × ℝ} (hp : p ∈ D0) :
    (3/16 : ℝ)*(p.2-p.1)/(|p.1| *|p.2|) ≤ logV c p := by
  obtain ⟨ha,hb,ha2,hb2⟩ := garfExact_roots hp
  have hu : p.1 < 0 := hp.1.trans_lt hp.2
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hV : 0 < |p.2| := abs_pos.mpr hp.2.ne
  have hba : b p ≤ a p := by
    dsimp only [a,b]
    exact Real.sqrt_le_sqrt (by linarith [hp.1])
  have hgap : p.2-p.1 = (a p-b p)*(a p+b p) := by nlinarith only [ha2,hb2]
  have hUeq : |p.1| = (a p)^2 := by rw [abs_of_neg hu]; exact ha2.symm
  have hVeq : |p.2| = (b p)^2 := by rw [abs_of_neg hp.2]; exact hb2.symm
  have hab : 0 < a p+b p := add_pos ha hb
  have hsq : (a p+b p)^2 ≤ 4*(a p)^2 := by
    have hh := mul_nonneg (show 0 ≤ a p-b p by linarith) (show 0 ≤ 3*a p+b p by positivity)
    nlinarith only [hh]
  have hgap0 : 0 ≤ a p-b p := sub_nonneg.mpr hba
  dsimp only [logV]
  rw [hgap,hUeq,hVeq]
  apply (div_le_div_iff₀ (by positivity : 0 < (a p)^2*(b p)^2)
    (by positivity : 0 < (b p)^2*(a p+b p))).2
  have hm := mul_nonneg (show 0 ≤ c^2-3/4 by linarith) hgap0
  have hn := mul_nonneg (show 0 ≤ 4*(a p)^2-(a p+b p)^2 by linarith) hgap0
  have h1 := mul_nonneg hm (show 0 ≤ (a p)^2 by positivity)
  have h2 := mul_nonneg hn (show 0 ≤ (3/16 : ℝ)*(b p)^2 by positivity)
  nlinarith only [h1,h2]

/-- Graph node RR-F1-H, H-low ( L39):
the source improved lapse-error weight is bounded relative to the positive
Garfinkle weight. Its residual exponent is at least one on the entire
source parameter interval, so one uniform initial-time smallness suffices. -/
theorem rrF1H_lapseErrorWeight {U V K x R B M : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hK : 0 < K)
    (hx0 : 3/4 ≤ x) (hx1 : x ≤ 1) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hKM : K^(1/2-x) ≤ M)
    (hcurve : K*U^(x+2) ≤ V) :
    B*R*(U^(x+1/2)*V^(-x-1/2)) ≤ B*M*U*(R/(U*V)) := by
  have hex : 1 ≤ x+3/2+(x+2)*(1/2-x) := by
    have hh := mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ x+3/2 by linarith)
    nlinarith only [hh]
  have hneg : 1/2-x ≤ 0 := by linarith only [hx0]
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hK (Real.rpow_pos_of_pos hU _)) hcurve hneg
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hU.le _),← Real.rpow_mul hU.le] at hp
  have hweight : U^(x+3/2)*V^(1/2-x) ≤ M*U := by
    calc
      _ ≤ U^(x+3/2)*(K^(1/2-x)*U^((x+2)*(1/2-x))) :=
        mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hU.le _)
      _ = K^(1/2-x)*U^(x+3/2+(x+2)*(1/2-x)) := by
        rw [← mul_assoc,mul_comm (U^(x+3/2)) (K^(1/2-x)),mul_assoc,← Real.rpow_add hU]
      _ ≤ M*U := mul_le_mul hKM
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1 hex)
        (Real.rpow_nonneg hU.le _) hM
  have heq : U^(x+1/2)*V^(-x-1/2) =
      U^(x+3/2)*V^(1/2-x)/(U*V) := by
    apply (eq_div_iff (mul_pos hU hV).ne').2
    calc
      _ = (U^(x+1/2)*U)*(V^(-x-1/2)*V) := by ring
      _ = U^(x+3/2)*V^(1/2-x) := by
        rw [← Real.rpow_add_one hU.ne',← Real.rpow_add_one hV.ne']
        congr 2 <;> ring
  rw [heq]
  have hh := mul_le_mul_of_nonneg_left hweight (show 0 ≤ B*R/(U*V) by positivity)
  convert hh using 1 <;> ring

end CriticalCollapse.RrChainA

module

public import CriticalCollapse.Proofs.RrChainC.DTGarfBounds
public import CriticalCollapse.Proofs.RrChainC.DTBackgroundTrace
public import CriticalCollapse.Proofs.GarfEight.Bounds
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe RrChainC GarfExact

/-- The source power Jacobian cancels the singular log-Garfinkle term.
The surviving Garfinkle lapse on a negative outgoing cone is its scalar
multiple plus a constant on that cone (arXiv v1 L.1071–1072 and L.1242). -/
theorem strip2G_garfLapseCancellation {n : ℕ} (hn : 1 ≤ n) {c u V : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*n)) (hV : V < 0)
    (hp : (u,inverseOutgoingChart n V) ∈ D0) :
    Real.log ((2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
      garfinkleOmega2 c (u,inverseOutgoingChart n V)) =
    (Real.log (2*(n : ℝ))-c^2*Real.log |u|) -
      2*c*garfinklePhi c (u,inverseOutgoingChart n V) := by
  let p := (u,inverseOutgoingChart n V)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < 2*(n : ℝ) := by linarith
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hu : u < 0 := hp.1.trans_lt hp.2
  have ha : 0 < a p := (garfExact_roots hp).1
  have hb : 0 < b p := (garfExact_roots hp).2.1
  have hab := add_pos ha hb
  have hVpow : -p.2 = |V|^(2*(n : ℝ)) := by
    dsimp [p,inverseOutgoingChart]
    rw [neg_neg,abs_of_neg hV,
      show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,Real.rpow_natCast]
  have hcanon : c^2*(2*(n : ℝ)) = 2*(n : ℝ)-1 := by
    rw [hc,div_mul_cancel₀ _ hN.ne']
  change Real.log ((2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*garfinkleOmega2 c p) =
    _ - 2*c*garfinklePhi c p
  rw [GarfProv.lapse_eq c hp,GarfProv.phi_eq c hp]
  unfold lapse logLapse base phi
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul hN.ne' (Real.rpow_pos_of_pos hW _).ne',Real.log_rpow hW,
    Real.log_div (pow_ne_zero _ hab.ne') (by positivity),
    Real.log_pow,Real.log_mul (by positivity : 4*a p ≠ 0) hb.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha.ne',
    Real.log_div hab.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have halog : Real.log (a p) = Real.log |u| / 2 := by
    rw [a,Real.log_sqrt (by dsimp [p]; linarith),abs_of_neg hu]
  have hblog : Real.log (b p) = ((2*(n : ℝ))*Real.log |V|)/2 := by
    rw [b,Real.log_sqrt (by rw [hVpow]; positivity),hVpow,Real.log_rpow hW]
  rw [halog,hblog]
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num,Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2
  rw [hlog4]
  calc
    _ = (Real.log (2*(n : ℝ))-c^2*Real.log |u|) -
        2*c*(-2*c*(Real.log (a p+b p)-Real.log 2)) +
        ((2*(n : ℝ)-1)-c^2*(2*(n : ℝ)))*Real.log |V| := by push_cast; ring
    _ = _ := by rw [hcanon,sub_self,zero_mul,add_zero]

/-- STRIP2-CLOSE §3.1 and arXiv v1 L.1301. On the closed negative Region I
segment the outgoing log-lapse jets are the power-chart error jets
plus the exact Garfinkle scalar contribution. No lower-order jet is
assumed to extend across the matching curve in this identity. -/
theorem strip2G_lapseTraceCancellation {S : Set (ℝ × ℝ)}
    {n : ℕ} (hn : 1 ≤ n) {c u left right : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*n)) (hlr : left < right) (hr0 : right < 0)
    (hS : S ⊆ D0) {Ω : ℝ × ℝ → ℝ} (hΩ : ContDiffOn ℝ 3 Ω S)
    (hpos : ∀ p ∈ S, 0 < Ω p)
    (hmap : ∀ V ∈ Icc left right, (u,inverseOutgoingChart n V) ∈ S)
    {F : ℝ → ℝ}
    (hF : ∀ V ∈ Icc left right,
      F V = Real.log ((2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*Ω (u,inverseOutgoingChart n V)))
    {j : ℕ} (hj : 1 ≤ j) (hj3 : j ≤ 3) {V : ℝ} (hV : V ∈ Icc left right) :
    let I := Icc left right
    let E := fun p => Real.log (Ω p)-Real.log (garfinkleOmega2 c p)
    let e := fun x => E (u,inverseOutgoingChart n x)
    let G := fun x : ℝ => garfinklePhi c (u,-|x|^(2*(n : ℝ)))
    iteratedDerivWithin j F I V =
      iteratedDerivWithin j e I V + (-2*c)*iteratedDerivWithin j G I V := by
  intro I E e G
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlr
  have hpath : ContDiffOn ℝ 3 (fun x => (u,inverseOutgoingChart n x)) I := by
    dsimp only [inverseOutgoingChart]
    fun_prop
  have hgLog : ContDiffOn ℝ 3 (fun p => Real.log (garfinkleOmega2 c p)) S :=
    (((garfExact_lapse_smooth c).1.of_le (by simp) : ContDiffOn ℝ 3 (logLapse c) D0).mono
      hS).congr (fun p hp => by rw [GarfProv.lapse_eq c (hS hp),lapse,Real.log_exp])
  have he : ContDiffOn ℝ 3 e I :=
    ((hΩ.log (fun p hp => (hpos p hp).ne')).sub hgLog).comp hpath hmap
  have hG0 : ContDiffOn ℝ 3 (garfinklePhi c) S :=
    (((garfExact_smooth c).2.of_le (by simp) : ContDiffOn ℝ 3 (GarfExact.phi c) D0).mono
      hS).congr (fun p hp => GarfProv.phi_eq c (hS hp))
  have qeq (x : ℝ) (hx : x ∈ I) : inverseOutgoingChart n x = -|x|^(2*(n : ℝ)) := by
    rw [inverseOutgoingChart,abs_of_neg (hx.2.trans_lt hr0),
      show 2*(n : ℝ) = ((2*n : ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  have hG : ContDiffOn ℝ 3 G I := (hG0.comp hpath hmap).congr (fun x hx => by
    dsimp [G,Function.comp_def]
    rw [qeq x hx])
  let k := Real.log (2*(n : ℝ))-c^2*Real.log |u|
  have hEq : EqOn F (fun x => k+(e x+(-2*c)*G x)) I := by
    intro x hx
    have hx0 := hx.2.trans_lt hr0
    have hnx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hJ : 0 < 2*(n : ℝ)*|x|^(2*(n : ℝ)-1) := by have := abs_pos.mpr hx0.ne; positivity
    have hgar : 0 < garfinkleOmega2 c (u,inverseOutgoingChart n x) := by
      rw [GarfProv.lapse_eq c (hS (hmap x hx))]
      exact Real.exp_pos _
    have H := strip2G_garfLapseCancellation hn hc hx0 (hS (hmap x hx))
    rw [Real.log_mul hJ.ne' hgar.ne'] at H
    rw [hF x hx,Real.log_mul hJ.ne' (hpos _ (hmap x hx)).ne']
    dsimp [k,e,E,G]
    rw [← qeq x hx]
    linarith only [H]
  have hE3 : ContDiffWithinAt ℝ j e I V := (he.of_le (by exact_mod_cast hj3)) V hV
  have hGj : ContDiffWithinAt ℝ j G I V := (hG.of_le (by exact_mod_cast hj3)) V hV
  rw [iteratedDerivWithin_congr hEq hV,iteratedDerivWithin_const_add (by omega : 0 < j),
    iteratedDerivWithin_fun_add hV hI hE3 (contDiffWithinAt_const.mul hGj),
    iteratedDerivWithin_const_mul hV hI _ hGj]

end CriticalCollapse.RrChainD

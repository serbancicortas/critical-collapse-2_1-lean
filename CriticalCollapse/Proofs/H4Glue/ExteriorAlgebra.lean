module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph node H4-EXT (H4-CHECK L75–79,237): normalize the thirteen
physical products with z the inverse square root, before applying their
separate weight estimates. -/
theorem h4Ext_products_normalize (s pu r4 r1 r2 r3 ru ruv ruvv pv puv pvv puvv pvvv : ℝ) :
    pu*r4/(2*s)-2*puvv*r1^2/s^3-15*pu*r1^4/(16*s^7)-3*pu*r2^2/(4*s^3)+
      3*puv*r3/(2*s)+3*puvv*r2/(2*s)+9*puv*r1^3/(8*s^5)-
      13*puv*r1*r2/(4*s^3)-5*pu*r1*r3/(4*s^3)-pvv*r1*ruv/(2*s^3)-
      pv*r1*ruvv/(4*s^3)-pvvv*r1*ru/(4*s^3)+9*pu*r1^2*r2/(4*s^5) =
    (1/2:ℝ)*pu*r4*s⁻¹-(2:ℝ)*puvv*r1*r1*s⁻¹*s⁻¹*s⁻¹-
      (15/16:ℝ)*pu*r1*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-
      (3/4:ℝ)*pu*r2*r2*s⁻¹*s⁻¹*s⁻¹+(3/2:ℝ)*puv*r3*s⁻¹+
      (3/2:ℝ)*puvv*r2*s⁻¹+(9/8:ℝ)*puv*r1*r1*r1*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹-
      (13/4:ℝ)*puv*r1*r2*s⁻¹*s⁻¹*s⁻¹-(5/4:ℝ)*pu*r1*r3*s⁻¹*s⁻¹*s⁻¹-
      (1/2:ℝ)*pvv*r1*ruv*s⁻¹*s⁻¹*s⁻¹-(1/4:ℝ)*pv*r1*ruvv*s⁻¹*s⁻¹*s⁻¹-
      (1/4:ℝ)*pvvv*r1*ru*s⁻¹*s⁻¹*s⁻¹+
      (9/4:ℝ)*pu*r1*r1*r2*s⁻¹*s⁻¹*s⁻¹*s⁻¹*s⁻¹ := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

end CriticalCollapse.H4Glue

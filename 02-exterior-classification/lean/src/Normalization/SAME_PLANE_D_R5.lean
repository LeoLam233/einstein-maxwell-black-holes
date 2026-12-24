import TOD2_NORM_PLANAR_SQUARES_R4
import TOD2_NORM_PLANAR_ENERGY_R4

/-! Close the manuscript's first whole-plane energy inequality
on the same uncut D,G,rotation and source. The canceled divergence
is integrable from the original three square energies; no
individual derivative of the multiplier is put in as a premise. -/
namespace EMClassification
open MeasureTheory Filter Function Set
open scoped Topology
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 3500000

theorem norm_planeDot_sup_price (u v : NormPlane) : |normDot u v|≤2*‖u‖*‖v‖ := by
  have u₁ : |u.1|≤‖u‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have u₂ : |u.2|≤‖u‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_right _ _
  have v₁ : |v.1|≤‖v‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_left _ _
  have v₂ : |v.2|≤‖v‖ := by rw [←Real.norm_eq_abs,Prod.norm_def]; exact le_max_right _ _
  unfold normDot
  calc
    _ ≤ |u.1*v.1|+|u.2*v.2| := abs_add_le _ _
    _ ≤ ‖u‖*‖v‖+‖u‖*‖v‖ := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul u₁ v₁ (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul u₂ v₂ (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem killingTail_actual_multiplier_div_L1_price
    (D G H a b e z K : ℝ) (_hK : 0≤K)
    (ha : |a|≤K) (hb : |b|≤K) (he : |e|≤(|D|+K*|G|)*H)
    (eq : z=2*D^2-a*G^2-2*D*G*b+2*e) :
    |z|≤4*D^2+(K+2*K^2)*G^2+2*H^2 := by
  have A := mul_le_mul_of_nonneg_right ha (sq_nonneg G)
  have B := mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*|D| * |G|)
  have E : 2*|e|≤2*(|D|+K*|G|)*H := by nlinarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤2)]
  have X := sq_nonneg (|D|-K*|G|)
  have Y := sq_nonneg (|D|-H)
  have Z := sq_nonneg (K*|G|-H)
  have X₀ : |D|^2=D^2 := sq_abs _
  have g₀ : K^2*|G|^2=K^2*G^2 := congrArg (fun v:ℝ=>K^2*v) (sq_abs _)
  have q₀ := abs_add_le (2*D^2-a*G^2-2*D*G*b) (2*e)
  have q₁ := abs_sub (2*D^2-a*G^2) (2*D*G*b)
  have q₂ := abs_sub (2*D^2) (a*G^2)
  rw [eq]
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2),sq_abs] at q₀ q₁ q₂
  nlinarith only [A,B,E,X,Y,Z,X₀,g₀,q₀,q₁,q₂,_hK]

theorem killingTail_same_plane_normD_paid
    (D G c : NormPlane→ℝ) (X R : NormPlane→NormPlane) (K : ℝ) (hK : 0≤K)
    (hD : Differentiable ℝ D) (hG : Differentiable ℝ G) (hc : Differentiable ℝ c)
    (hX : Differentiable ℝ X)
    (a b a' b' : NormPlane→ℝ)
    (sq : ∀p z,normPlaneAct (a p) (b p) (a' p) (b' p)
      (normPlaneAct (a p) (b p) (a' p) (b' p) z)=(-(c p)) • z)
    (xc : ∀p,X p=normPlaneAct (a p) (a' p) (b p) (b' p) p)
    (mix : ∀p,normGrad D p=normPlaneAct (a p) (b p) (a' p) (b' p) (normGrad G p)+R p)
    (ca : ∀p,|normDiv (fun y=>c y • y) p|≤K) (cb : ∀p,|normDiv X p|≤K)
    (xbound : ∀p,‖X p‖≤K*‖p‖)
    (hD₂ : Integrable (fun p=>D p^2)) (hG₂ : Integrable (fun p=>G p^2))
    (hR₂ : Integrable (fun p=>(2*‖p‖*‖R p‖)^2))
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (hflux : let V : NormPlane→NormPlane:=fun y=>(D y^2-c y*G y^2) • y-(2*D y*G y) • X y
      ∀r:ℝ,1≤r→∀u∈Icc (-r) r,
          |(V (r,u)).1|≤C*r^(-1-δ:ℝ) ∧ |(V (-r,u)).1|≤C*r^(-1-δ:ℝ) ∧
          |(V (u,r)).2|≤C*r^(-1-δ:ℝ) ∧ |(V (u,-r)).2|≤C*r^(-1-δ:ℝ))
    (cont : Continuous (normDiv (fun y=>(D y^2-c y*G y^2) • y-(2*D y*G y) • X y))) :
    (∫p,D p^2)≤(K+3*K^2)*(∫p,G p^2)+3*(∫p,(2*‖p‖*‖R p‖)^2) := by
  let V : NormPlane→NormPlane := fun y=>(D y^2-c y*G y^2) • y-(2*D y*G y) • X y
  let A : NormPlane→ℝ := normDiv (fun y=>c y • y)
  let B := normDiv X
  let H := fun p=>2*‖p‖*‖R p‖
  let E := fun p=>normDot (D p • p-G p • X p) (R p)
  have hH (p : NormPlane) : 0≤H p := by unfold H; positivity
  have hE (p : NormPlane) : |E p|≤(|D p|+K*|G p|)*H p := by
    have W : ‖D p • p-G p • X p‖≤(|D p|+K*|G p|)*‖p‖ := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have A₀ := mul_le_mul_of_nonneg_left (xbound p) (abs_nonneg (G p))
      nlinarith only [A₀]
    refine (norm_planeDot_sup_price _ _).trans ?_
    have P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left W (by norm_num : (0:ℝ)≤2)) (norm_nonneg (R p))
    exact P.trans_eq (by unfold H; ring)
  have eq (p : NormPlane) : normDiv V p=2*D p^2-A p*G p^2-2*D p*G p*B p+2*E p := by
    have W := killingTail_actual_twist_multiplier_divergence D G c X R p (hD p) (hG p) (hc p) (hX p)
      (a p) (b p) (a' p) (b' p) (sq p) (xc p) (mix p)
    unfold V A B E
    rw [W]
    ring
  have hV : Differentiable ℝ V := by
    intro x
    have dp : DifferentiableAt ℝ (fun y=>D y*D y-c y*(G y*G y)) x :=
      ((hD x).mul (hD x)).sub ((hc x).mul ((hG x).mul (hG x)))
    have dq : DifferentiableAt ℝ (fun y=>2*D y*G y) x :=
      ((differentiableAt_const (2:ℝ)).mul (hD x)).mul (hG x)
    apply ((dp.smul differentiableAt_id).sub (dq.smul (hX x))).congr_of_eventuallyEq
    filter_upwards [] with y
    simp [V,pow_two]
  have dV : Integrable (normDiv V) := by
    have dom := ((hD₂.const_mul 4).add (hG₂.const_mul (K+2*K^2))).add (hR₂.const_mul 2)
    refine dom.mono' cont.aestronglyMeasurable (Eventually.of_forall fun p=>?_ )
    rw [Real.norm_eq_abs]
    exact killingTail_actual_multiplier_div_L1_price (D p) (G p) (H p) (A p) (B p) (E p)
      (normDiv V p) K hK (ca p) (cb p) (hE p) (eq p)
  have green := killingTail_planar_vanishing_actual_square_flux V hV dV δ C hδ hC hflux
  exact killingTail_divergence_genuine_plane_energy V D G H A B E K volume hK hD₂ hG₂
    hR₂ dV green hH ca cb hE eq

end
end EMClassification
#print axioms EMClassification.norm_planeDot_sup_price
#print axioms EMClassification.killingTail_actual_multiplier_div_L1_price
#print axioms EMClassification.killingTail_same_plane_normD_paid

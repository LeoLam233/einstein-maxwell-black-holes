import C30RSeatEndsTheOneActualHorizonScreenMetricTurnsItsNativeMaxwellHodgeIntoASignedComplexStructureAndReadsExactlyThePhysicalEnergyOfEachAngularOneFormR3
import C30RSeatEndsTheNormalizedCountedZeroGravityMaterialEndItselfHasTheGenuineEinsteinAndSourceFreeMaxwellHorizonScreenEquationsOnEveryOneOfItsOwnNativeAngularRoomsR2
import C30RSeatEndsTheDensityEquationOnTheActualChargedScreenDeterminesItsOwnGaussCurvatureAndRemovesEveryDerivativeOfCurvatureFromTheTraceFreeShearOfItsTrueMaterialDriftR3
open Set Filter Function Matrix
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive EMClassification.Tod4 EMClassification.WedgeEdge EMClassification.Tod3.StationaryRicci
noncomputable section

private theorem nh_weight_product
 (i:Fin 2)(x:SpaceTimeModel)(f g:SpaceTimeModel→ℝ)(df:DifferentiableAt ℝ f x)(dg:DifferentiableAt ℝ g x):
 originalNHNativeAngularDerivative i (fun z=>f z*g z) x=
 originalNHNativeAngularDerivative i f x*g x+f x*originalNHNativeAngularDerivative i g x:=by
 have d:=(df.hasFDerivAt.mul dg.hasFDerivAt).fderiv
 change fderiv ℝ (fun z=>f z*g z) x (eAxis (actualNHScreenIx i))=_
 rw [show fderiv ℝ (fun z=>f z*g z) x=_ from d]
 simp only [originalNHNativeAngularDerivative,chartPartial,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
 ring
/-- The Maxwell square in C30R is formed from the very same metric Hodge
star and the same electric and magnetic traces, everywhere on the physical
zero section. In particular dJ below is the derivative of U²+V². -/
theorem the_true_charged_horizon_maxwell_equation_identifies_the_differential_of_its_own_weighted_potentials_and_the_whole_error_energy_with_the_original_angular_two_form
 {O:Set SpaceTimeModel}(g:ActualSmoothNHWrittenData O)(op:IsOpen O)
 (x:SpaceTimeModel)(hx:x∈O)(ax:axisRead 1 x=0)
 (einstein:∀ i j,ricci g.metric x i j=2*emStress g.metric g.field x i j)
 (maxwell:∀ i j k,exteriorDerivative (hodgeTwo g.metric g.field) x i j k=0)
 (Γ:SpaceTimeModel→ℝ)(gs:ContDiffOn ℝ ∞ Γ O)(gp:0<Γ x):
 let β:=actualNHScreenPhysicalMagnetism g.a g.b g.c g.ζ
 let U:=fun z=>Γ z*g.ψ z;let V:=fun z=>Γ z*β z
 let J:=fun z=>U z*U z+V z*V z
 let d: (SpaceTimeModel→ℝ)→Fin 2→ℝ:=fun f i=>originalNHNativeAngularDerivative i f x
 let h:=fun i=>actualNHScreenOneForm g.h₁ g.h₂ i x
 let W:=d Γ + Γ x • h
 let A:Fin 2→ℝ:=(Γ x)⁻¹ • W
 let E:=originalMaterialScreenStarLinear g.a g.b g.c x
 let B:=d V-U x • E A
 E B=d U+V x • E A ∧
 -2*actualNHScreenDensity g.a g.b g.c x*(∑i:Fin 2,∑j:Fin 2,actualNHScreenInverse g.a g.b g.c x i j*B i*B j)=
  2*actualNHScreenWedge (d U) (d V)-actualNHScreenWedge (d J) (E A):=by
 intro β U V J d h W A E B
 have sm(f:SpaceTimeModel→ℝ)(hf:ContDiffOn ℝ ∞ f O):DifferentiableAt ℝ f x:=(hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
 have dg:=sm Γ gs
 have dψ:=sm g.ψ g.ψC
 have dβ:=sm β g.screen_magnetic_scalar_smooth
 have du:DifferentiableAt ℝ U x:=dg.mul dψ
 have dv:DifferentiableAt ℝ V x:=dg.mul dβ
 have star:=the_star_of_the_genuine_positive_angular_metric_squares_to_minus_identity_and_its_wedge_with_the_original_one_form_is_minus_the_true_norm_times_the_actual_area g.a g.b g.c x (g.positive x hx)
 have raw:= (g.actual_same_sourcefree_electrovac_produces_near_horizon_screen_equations op x hx ax einstein maxwell).2.2
 change E (d β-β x • h)=d g.ψ-g.ψ x • h at raw
 have mag:E (d β)=d g.ψ-g.ψ x • h+β x • E h:=by
   apply sub_eq_iff_eq_add.mp
   simpa only [map_sub,map_smul] using raw
 have ur:d U=g.ψ x • d Γ+Γ x • d g.ψ:=by
   funext i;change originalNHNativeAngularDerivative i (fun z=>Γ z*g.ψ z) x=_
   rw [nh_weight_product i x Γ g.ψ dg dψ];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d];ring
 have vr:d V=β x • d Γ+Γ x • d β:=by
   funext i;change originalNHNativeAngularDerivative i (fun z=>Γ z*β z) x=_
   rw [nh_weight_product i x Γ β dg dβ];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d];ring
 have eu:E B=d U+V x • E A:=by
   change E (d V-U x • E A)=d U+V x • E A
   rw [map_sub,map_smul,star.1 A,vr,ur]
   simp only [A,W,map_smul,map_add,mag]
   funext i
   simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,U,V]
   field_simp [gp.ne'];ring
 have dj:d J=(2*U x) • d U+(2*V x) • d V:=by
   funext i
   have add:=((du.mul du).hasFDerivAt.add (dv.mul dv).hasFDerivAt).fderiv
   change fderiv ℝ (fun z=>U z*U z+V z*V z) x (eAxis (actualNHScreenIx i))=_
   rw [show fderiv ℝ (fun z=>U z*U z+V z*V z) x=_ from add]
   change originalNHNativeAngularDerivative i (fun z=>U z*U z) x+originalNHNativeAngularDerivative i (fun z=>V z*V z) x=_
   rw [nh_weight_product i x U U du du,nh_weight_product i x V V dv dv]
   simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,d];ring
 refine ⟨eu,?_⟩
 calc
  -2*actualNHScreenDensity g.a g.b g.c x*(∑i:Fin 2,∑j:Fin 2,actualNHScreenInverse g.a g.b g.c x i j*B i*B j)=2*actualNHScreenWedge (E B) B:=by rw [star.2 B B];ring
  _=2*actualNHScreenWedge (d U) (d V)-actualNHScreenWedge (d J) (E A):=by
    rw [eu,dj]
    simp only [B,actualNHScreenWedge,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul];ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_charged_horizon_maxwell_equation_identifies_the_differential_of_its_own_weighted_potentials_and_the_whole_error_energy_with_the_original_angular_two_form

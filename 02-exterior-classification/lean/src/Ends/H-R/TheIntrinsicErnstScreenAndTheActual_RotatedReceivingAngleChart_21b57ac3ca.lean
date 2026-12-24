import C30RSeatEndsTheGenuineStationaryAngularMotionOfTheOriginalExtremeMaterialCapPreservesEveryCanonicalRankOneScreenAndCarriesItsPhysicalCorotatingDriftAtEveryTime
import C30RSeatEndsTheParameterizedInstalledExtremeCapIsExactlyItsActualNormalizedCorotatingFourMetricInTheTrueInverseSwitchCoordinatesOnBothPagesAtEveryPhysicalTimeR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Matrix Tod4 Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M U C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

private theorem trueRimChartUndo
   (a:OpenPartialHomeomorph C Ω)(x:C)(xs:x∈a.source)
   (f:ContMDiffAt PC PC ∞ a x)(b:ContMDiffAt PC PC ∞ a.symm (a x))(v:TangentSpace PC x):
   mfderiv PC PC a.symm (a x) (mfderiv PC PC a x v)=v:=by
 have g: (a.symm ∘ (a:C→Ω))=ᶠ[𝓝 x] id:=by
   filter_upwards [a.open_source.mem_nhds xs] with y hy using a.left_inv hy
 have z:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(a.symm:Ω→C)) (f:=(a:C→Ω)) x
     (b.mdifferentiableAt (by simp)) (f.mdifferentiableAt (by simp)) v
 rw [g.mfderiv_eq,mfderiv_id] at z
 exact z.symm


/-- The generator of the genuinely signed clock seen in any actual smooth
receiving angle chart is its real chart velocity, with the same time unit. -/
theorem the_original_signed_stationary_angle_on_a_physical_receiving_room_has_the_actual_scalar_multiple_of_its_same_native_time_derivative
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (σ:ℝ)(θ:OpenPartialHomeomorph C Ω)(ys:ContMDiffOn PC PC ∞ θ θ.source)(y:C)(hy:y∈θ.source):
 let X:=mfderiv RModel PC (fun t:ℝ=>P.eval (σ*t) y) 0 (1:ℝ)
 mfderiv PC PC θ y X=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0:=by
 intro X
 let p:=fun t:ℝ=>P.eval t y
 let pσ:=fun t:ℝ=>P.eval (σ*t) y
 have p0:p 0=y:=P.zero y
 have h0:pσ 0=y:=by simp [pσ,P.zero]
 have ps:ContMDiff RModel PC ∞ p:=flow.comp (contMDiff_id.prodMk contMDiff_const)
 have mult:ContMDiff RModel RModel ∞ (fun t:ℝ=>σ*t):=contMDiff_iff_contDiff.mpr (contDiff_const.mul contDiff_id)
 have pss:ContMDiff RModel PC ∞ pσ:=ps.comp mult
 have θp:ContMDiffAt PC PC ∞ θ (p 0):=p0.symm ▸ ys.contMDiffAt (θ.open_source.mem_nhds hy)
 have θs:ContMDiffAt PC PC ∞ θ (pσ 0):=h0.symm ▸ ys.contMDiffAt (θ.open_source.mem_nhds hy)
 have reg:ContDiffAt ℝ ∞ (fun t:ℝ=>θ (P.eval t y)) 0:=contMDiffAt_iff_contDiffAt.mp (θp.comp 0 ps.contMDiffAt)
 have deriv0:HasDerivAt (fun t:ℝ=>θ (P.eval t y)) (deriv (fun t:ℝ=>θ (P.eval t y)) 0) (σ*0):=by
   simpa only [mul_zero] using (reg.differentiableAt (by simp)).hasDerivAt
 have scale0:HasDerivAt (fun t:ℝ=>σ*t) σ 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul σ
 have actual:HasDerivAt (fun t:ℝ=>θ (P.eval (σ*t) y)) (σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0) 0:=deriv0.scomp 0 scale0
 have man:=((θs.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (pss.mdifferentiableAt (by simp)).hasMFDerivAt)
 have native:HasDerivAt (fun t:ℝ=>θ (P.eval (σ*t) y)) (mfderiv PC PC θ (pσ 0) X) 0:=(hasMFDerivAt_iff_hasFDerivAt.mp man).hasDerivAt
 let value:=fun a:C=>(mfderiv PC PC θ a (show Ω from X):Ω)
 exact (congrArg value h0).symm.trans (native.unique actual)

/-- The same original generator, scalar triple and positive physical
screen which define the old cap give its deformed receiving-coordinate
screen by pullback of the intrinsic rank-one formula. No equality of
abstractly chosen screens or two independently selected caps is used. -/
theorem the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (θ:OpenPartialHomeomorph C Ω)(forward:ContMDiffOn PC PC ∞ θ θ.source)(back:ContMDiffOn PC PC ∞ θ.symm θ.target)
 (σ s:ℝ)(y:C)(ys:y∈θ.source)
 (γ:∀x:C,TangentSpace PC x→TangentSpace PC x→ℝ)(Γ:C→ℝ)(tr:C→ℝ×ℝ×ℝ)
 (g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(v:Ω)(n:ℝ)
 (Oγ:∀u w:Ω,g u w=γ y (mfderiv PC PC θ.symm (θ y) u) (mfderiv PC PC θ.symm (θ y) w))
 (OY:v=σ • deriv (fun t:ℝ=>θ (P.eval t y)) 0)(OΓ:n=Γ y):
 let X:=mfderiv RModel PC (fun t:ℝ=>P.eval (σ*t) y) 0 (1:ℝ)
 let d:=mfderiv PC PC θ.symm (θ y)
 let q:=γ y X X
 let u:=tr y
 let l:=actualAngularCapJitter s
 let h:=actualAngularCapCanonicalFactor s q u.1 u.2.1 u.2.2
 let h':=actualAngularCapCanonicalFactor s (g v v) u.1 u.2.1 u.2.2
 h'*n=h*Γ y ∧ ∀a b:Ω,
 (h' • c30rTod5NativeSharpEndScreen g v l) a b=
 h*(γ y (d a) (d b)-l*(2+l*q)/(1+l*q)^2*γ y X (d a)*γ y X (d b)):=by
 intro X d q u l h h'
 have fwd:ContMDiffAt PC PC ∞ θ y:=forward.contMDiffAt (θ.open_source.mem_nhds ys)
 have bwd:ContMDiffAt PC PC ∞ θ.symm (θ y):=back.contMDiffAt (θ.open_target.mem_nhds (θ.map_source ys))
 have vel:mfderiv PC PC θ y X=v:=(the_original_signed_stationary_angle_on_a_physical_receiving_room_has_the_actual_scalar_multiple_of_its_same_native_time_derivative P flow σ θ forward y ys).trans OY.symm
 have dv:d v=X:= by rw [←vel]; exact trueRimChartUndo θ y ys fwd bwd X
 have sq:g v v=q:=by rw [Oγ,dv]
 have row(a:Ω):g v a=γ y X (d a):=by rw [Oγ,dv]
 have coeff:h'=h:=by dsimp only [h',h];rw [sq]
 refine ⟨by rw [coeff,OΓ],?_⟩
 intro a b
 change h'*(g a b-c30rTod5NativeEndRankCoefficient l (g v v)*(g v a*g v b))=_
 rw [coeff,sq,row,row,Oγ]
 dsimp only [c30rTod5NativeEndRankCoefficient]
 ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_rotated_angle_readings_of_the_fixed_native_cap_seed_and_its_own_three_potential_Ernst_deformation_are_the_intrinsic_screen_on_every_original_receiving_tangent

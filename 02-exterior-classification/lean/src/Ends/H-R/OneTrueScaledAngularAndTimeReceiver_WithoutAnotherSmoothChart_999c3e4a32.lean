import C30RTod5TheActualScaledInnerBarrierOnItsOneSignedFillingReturnsItsTrueBothGraphSignsInWhateverExistingSolverRoomIsUsedR2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
namespace EMClassification.Tod4
open Filter Set Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.SpinClifford
open scoped BigOperators ContDiff Topology
noncomputable section
set_option autoImplicit false

/-- No additional differentiability of the old comparison graph in
a chosen solver's coordinates is needed.  Its smooth radial profile is
read in a physical regular four-dimensional frame.  Restrict that
frame's actual local inverse to the stationary plane through the point. -/
theorem c30r_the_genuine_regular_material_power_frame_pays_the_local_second_derivative_of_the_actual_same_old_spatial_height_without_an_extra_graph_chart
 (F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)(fc:ContDiffAt ℝ ∞ F z)
 (unit:IsUnit (actualChartJacobian F z).det)(ε ρ:ℝ)
 (U:SpaceModel→ℝ)(h:ℝ→ℝ)(hs:ContDiffAt ℝ 2 h (ε*z 1-ρ))
 (read:∀ᶠ w in 𝓝 z,U (actualAxisRepack (F w)).2=h (ε*w 1-ρ)):
 ∃V:Set SpaceModel,IsOpen V ∧ (actualAxisRepack (F z)).2∈V ∧ ContDiffOn ℝ 2 U V:=by
 classical
 let D:=fderiv ℝ F z
 let j:=actualChartJacobian F z
 have dj:Function.Injective j.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det j).mpr unit)
 have fd:=fc.differentiableAt (by simp)
 have col (v:SpaceTimeModel):j.mulVec (fun i=>v i)=fun a=>(D v) a:=by
   funext a
   let d:SpaceTimeModel→L[ℝ]ℝ:=(axisRead a).comp D
   have expand:=congrArg (fun w:SpaceTimeModel=>d w) (sum_smul_eAxis v)
   simp only [map_sum,map_smul,smul_eq_mul] at expand
   change (∑i:Ix4,actualChartJacobian F z a i*v i)=d v
   rw [←expand]
   apply Finset.sum_congr rfl
   intro i _
   rw [actual_axis_jacobian F z fd a i,mul_comm]
   rfl
 have inj:Injective D:=by
   intro u v huv
   have hv:(fun i=>u i)=(fun i=>v i):=dj ((col u).trans ((congrArg (fun w:SpaceTimeModel=>fun a=>w a) huv).trans (col v).symm))
   ext a;exact congrFun hv a
 have sur:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
 let V:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
 have fV:HasFDerivAt F V.toContinuousLinearMap z:=fd.hasFDerivAt
 let B:=fc.toOpenPartialHomeomorph F fV (by simp)
 have bz:z∈B.source:=fc.mem_toOpenPartialHomeomorph_source fV (by simp)
 have bz':F z∈B.target:=B.map_source bz
 have db:ContDiffAt ℝ ∞ B.symm (F z):=fc.to_localInverse fV (by simp)
 have inv:B.symm (F z)=z:=B.left_inv bz
 let t:=(actualAxisRepack (F z)).1
 let y:=(actualAxisRepack (F z)).2
 let embed:=fun v:SpaceModel=>actualAxisRepack.symm (t,v)
 have emb:ContDiff ℝ ∞ embed:=actualAxisRepack.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
 have orig:embed y=F z:=actualAxisRepack.symm_apply_apply _
 have iz:B.symm (embed y)=z:=(congrArg B.symm orig).trans inv
 let g:=B.symm∘embed
 have dg:ContDiffAt ℝ ∞ g y:=(orig.symm ▸ db).comp y emb.contDiffAt
 have nbh:∀ᶠ w in 𝓝 y,embed w∈B.target:=emb.continuous.continuousAt.eventually (B.open_target.mem_nhds (orig.symm ▸ bz'))
 have dg0:g y=z:=iz
 have atg:∀ᶠ w in 𝓝 y,U (actualAxisRepack (F (g w))).2=h (ε*(g w) 1-ρ):=dg.continuousAt.eventually (dg0.symm ▸ read)
 have wrote:U=ᶠ[𝓝 y]fun w=>h (ε*(g w) 1-ρ):=by
   filter_upwards [nbh,atg] with w bw observed
   have rw₀:F (g w)=embed w:=B.right_inv bw
   rw [rw₀] at observed
   simpa only [embed,ContinuousLinearEquiv.apply_symm_apply] using observed
 have w0:ε*(g y) 1-ρ=ε*z 1-ρ:=by rw [dg0]
 have dρ:ContDiffAt ℝ 2 (fun w:SpaceModel=>ε*(g w) 1-ρ) y:=
   (contDiffAt_const.mul (((axisRead (1:Ix4)).contDiff.contDiffAt.comp y dg).of_le (by simp))).sub contDiffAt_const
 have regular:ContDiffAt ℝ 2 U y:=(ContDiffAt.comp y (w0.symm ▸ hs) dρ).congr_of_eventuallyEq wrote
 obtain ⟨O,oh,smooth⟩:=regular.contDiffOn (m:=2) le_rfl (by simp)
 obtain ⟨O',incl,op,mem⟩:=mem_nhds_iff.mp oh
 exact ⟨O',op,mem,smooth.mono incl⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_the_genuine_regular_material_power_frame_pays_the_local_second_derivative_of_the_actual_same_old_spatial_height_without_an_extra_graph_chart

import C30RTod5TheSameMeasuredExtremePhysicalNormalPaysItsActualOldJacobiLapseAtEveryPointOfItsOwnFixedAlphaRoof
import C30RTod5EveryActualDeepOrbitOfTheSameExtremeOldSectionIsTheCentralRadiusOfItsOwnTrueFixedAlphaScaledRoof
import C30RTod5TheActualSmoothFiniteRimsInTheirOwnCorotatingAnglePayOneEntireOldJacobiLapseTraceR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- This is the material label seen by the *same* old physical orbit at
scale its exact radius, after undoing the fast flow and the slow one in their
actual order. -/
def c30rTod5ActualExtremeOldCentralAlpha (e:OpenPartialHomeomorph Q (ℝ×Y))
    (P:ℝ→Y→Y)(Φ:Y×ℝ→Y)(u:Q→ℝ)(σ:ℝ)(p:ℝ×Y):Y:=
  Φ (P (σ*u (e.symm p)) p.2,Real.exp (-p.1)*(σ*u (e.symm p)))

/-- A common small first jet bound in this one genuine angular
chart pays the uniform original lapse at every actual old point
whose moving material label it receives. The literal old orbit is
not replaced by a nearby point. -/
theorem c30rTod5_the_exact_fixed_alpha_center_returns_every_deep_original_point_with_the_small_lapse_of_its_own_actual_old_graph
    (N:RestActualOriginalPhysicalEndReceipt H τ)(one:N.a=1)
    {u:Q→ℝ}{k:OpenPartialHomeomorph Q V}
    (K:RestMassActualOneGraphNativeADMBook H τ N u k)(tag:K.hasNativeWindows)
    (e:OpenPartialHomeomorph Q (ℝ×Y))(a:OpenPartialHomeomorph Y Ω)
    (P:ℝ→Y→Y)(Φ:Y×ℝ→Y)
    (P0:∀y,P 0 y=y)(Pa:∀s t y,P (s+t) y=P s (P t y))
    (F0:∀y,Φ (y,0)=y)(Fa:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (h:ℝ×Y→ℝ)(σ l:ℝ)
    (read:∀p∈e.target,l<p.1→
      h (p.1,Φ (P (σ*u (e.symm p)) p.2,Real.exp (-p.1)*(σ*u (e.symm p))))=
        σ*u (e.symm p))
    (X:ℝ→E→M)(T:ℝ→E→E)(U S₀:Set V)(Uo:IsOpen U)(SOpen:IsOpen S₀)(Ssub:S₀⊆U)
    (η m B:ℝ)(ηp:0<η)(mp:0<m)(B0:0≤B):
    letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    let sₒ:=restMassActualOriginalGraphSection H τ N u
    let ζ:=c30rTod5ActualExtremeOldCentralAlpha e P Φ u σ
    let Eα:Ω→V:=fun v=>endUnitAxis 0+v.1•endUnitAxis 1+v.2•endUnitAxis 2
    let α:=fun x:V=>a.symm (x 1,x 2)
    let d:=fun ε (x:V)=> -Real.log (ε*x 0)
    let w:=fun ε x=>ε*h (d ε x,α x)
    let j:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    let q:=fun ε (x:V)=>e.symm (d ε x,P (-(w ε x/ε)) (Φ (α x,-(x 0*w ε x))))
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ sₒ→
    (∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (w ε) U ∧
      ∀x∈U,ContMDiffAt NativeSpaceTimeModel STModel ∞ (X ε) (j ε x) ∧
        X ε (j ε x)=sₒ (q ε x))→
    (∀ε∈Ioo (0:ℝ) η,∀x∈S₀,
      let z:=j ε x
      (G ε z).transpose=G ε z ∧ IsUnit (G ε z).det ∧
      m≤actualGraphNativeFullJetPressure (G ε) (actualGraphFullJetDisplay (w ε) x) ∧
      mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z) ∧
      |T ε z 0|≤ε ∧ ‖T ε z‖≤B)→
    (∀v>0,∃ρ>0,∀ε∈Ioo (0:ℝ) ρ,∀x∈S₀,∀i:Ix3,
      |fderiv ℝ (w ε) x (endUnitAxis i)|≤v)→
    ∀y∈a.source,Eα (a y)∈S₀→
      ∀b>0,∃O:Set Y,IsOpen O ∧ y∈O ∧ ∃r>0,∀p∈e.target,
        ζ p∈O→Real.exp (-p.1)<r→|K.N (e.symm p)|<b:=by
  letI:ChartedSpace V Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro sₒ ζ Eα α d w j G q us ss ro measures slopes y ya yS b bp
  have af:Continuous Eα:=by dsimp only [Eα];fun_prop
  have aca:ContinuousAt a y:=a.continuousOn.continuousAt (a.open_source.mem_nhds ya)
  have ac:ContinuousAt (Eα∘a) y:=af.continuousAt.comp aca
  have near:(a.source∩(Eα∘a) ⁻¹' S₀)∈𝓝 y:=
    inter_mem (a.open_source.mem_nhds ya) (ac (SOpen.mem_nhds yS))
  obtain ⟨O,Os,Oo,yO⟩:=_root_.mem_nhds_iff.mp near
  let v:=b*Real.sqrt m/(2*(3*B+1))
  have vs:0<v:=div_pos (mul_pos bp (Real.sqrt_pos.mpr mp)) (by positivity)
  obtain ⟨ρ,ρp,sl⟩:=slopes v vs
  let r:=min (Real.exp (-l)) (min η (min ρ (b*Real.sqrt m/2)))
  have rp:0<r:=lt_min (Real.exp_pos _) (lt_min ηp (lt_min ρp (half_pos (mul_pos bp (Real.sqrt_pos.mpr mp)))))
  refine ⟨O,Oo,yO,r,rp,?_⟩
  intro p pp pO pr
  obtain ⟨za,Sp⟩:=Os pO
  have pl:l<p.1:=by
    have hh:Real.exp (-p.1)<Real.exp (-l):=pr.trans_le (min_le_left _ _)
    exact (neg_lt_neg_iff).mp (Real.exp_lt_exp.mp hh)
  let ε:=Real.exp (-p.1)
  let x:=Eα (a (ζ p))
  have ep:0<ε:=Real.exp_pos _
  have pr':ε<min η (min ρ (b*Real.sqrt m/2)):=pr.trans_le (min_le_right _ _)
  have eη:ε∈Ioo (0:ℝ) η:=⟨ep,pr'.trans_le (min_le_left _ _)⟩
  have eρ:ε∈Ioo (0:ℝ) ρ:=⟨ep,pr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have small:ε<b*Real.sqrt m/2:=pr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have xc:x 0=1 ∧ (x 1,x 2)=a (ζ p):=by
    simp [x,Eα,endUnitAxis,PiLp.add_apply,PiLp.smul_apply]
  have az:α x=ζ p:=by
    change a.symm (x 1,x 2)=_
    rw [xc.2,a.left_inv za]
  have rootEq:q ε x=e.symm p:=by
    have qmem:e.symm p∈e.source:=e.map_target pp
    have pe:e (e.symm p)=p:=e.right_inv pp
    have res:=c30rTod5_the_actual_old_orbit_at_every_deep_logarithmic_point_returns_as_the_central_radius_of_its_same_fixed_alpha_regraph
      e P Φ P0 Pa F0 Fa u h σ l read (e.symm p) qmem (by rwa [pe])
    rw [pe] at res
    change e.symm (d ε x,P (-(w ε x/ε)) (Φ (α x,-(x 0*w ε x))))=_
    simpa only [d,w,xc.1,az,ζ,c30rTod5ActualExtremeOldCentralAlpha,mul_one,Real.log_exp,neg_neg,ε] using res.2.2
  obtain ⟨wS,geom⟩:=ro ε eη
  obtain ⟨sym,unit,pr₀,push,clock,Bnd⟩:=measures ε eη x Sp
  have out:=c30rTod5_the_genuine_old_extreme_roof_with_small_first_columns_pays_the_lapse_of_the_same_original_native_Jacobi_graph
    N one K tag (X ε) (q ε) (w ε) (T ε) U Uo x (Ssub Sp) ε v m B ep.le vs.le mp B0
    us ss wS (geom x (Ssub Sp)).1 (fun y hy=>(geom y hy).2) sym unit pr₀ push clock Bnd (sl ε eρ x Sp)
  rw [rootEq] at out
  have h₀:v*(3*B)≤b*Real.sqrt m/2:=by
    have v0:0≤v:=vs.le
    have ev:v*(3*B+1)=b*Real.sqrt m/2:=by
      dsimp only [v]
      field_simp [show 3*B+1≠0 by positivity] <;> ring
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) v0).trans_eq ev
  have hs:(ε+v*(3*B))/Real.sqrt m<b:=
    (div_lt_iff₀ (Real.sqrt_pos.mpr mp)).mpr (by linarith only [small,h₀])
  exact out.trans_lt hs

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_fixed_alpha_center_returns_every_deep_original_point_with_the_small_lapse_of_its_own_actual_old_graph

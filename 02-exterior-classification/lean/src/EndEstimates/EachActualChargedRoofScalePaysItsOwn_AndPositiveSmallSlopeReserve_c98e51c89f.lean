import C30RTod6EachActualChargedGaussianPaysItsWholeStationaryAndErnstAmbientBookOnOneOriginalFixedAlphaRoomForBothActualSections
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- A genuinely timelike coordinate covector controls the whole fixed-slope
neighborhood for every inverse matrix in a bounded chamber. The size depends
only on the measured matrix bound and the given nonzero clock reserve. -/
theorem c30rTod6_the_single_original_inverse_clock_floor_pays_a_uniform_positive_pressure_for_every_small_measured_slope
 (A c:ℝ)(cp:0<c):∃b>0,∀(g:Mat)(p:V₃),‖g⁻¹‖≤A→c≤ -(g⁻¹ 0 0)→‖p‖<b→
 c/2≤c30rTod5OwnMatrixConormalPressure (g,p):=by
 let U:=closedBall (0:Mat) A ×ˢ closedBall (0:V₃) 1
 let P:Mat×V₃→ℝ:=fun z=>c30rTod5SameInverseMatrixSlopeSquare z.1 z.2
 let ent(i j:Ix4):Mat→L[ℝ]ℝ:=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>ℝ) j).comp
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Ix4=>Ix4→ℝ) i)
 have rc(i j:Ix4):Continuous (fun y:Mat×V₃=>y.1 i j):=(ent i j).continuous.comp continuous_fst
 have pc(i:Ix3):Continuous (fun y:Mat×V₃=>y.2 i):=(show V₃→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) i).continuous.comp continuous_snd
 have smooth:Continuous P:=((continuous_const.sub (rc 0 0)).add (continuous_const.mul
      (continuous_finset_sum _ (fun i _=>(rc 0 i.succ).mul (pc i))))).sub
      (continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>
        ((rc i.succ j.succ).mul (pc i)).mul (pc j))))
 have kc:IsCompact U:=(isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
 obtain ⟨a,ap,near⟩:=Metric.uniformContinuousOn_iff.mp (kc.uniformContinuousOn_of_continuous smooth.continuousOn) (c/2) (half_pos cp)
 refine ⟨min a 1,lt_min ap one_pos,?_⟩
 intro g p inv clock sl
 have gin:g⁻¹∈closedBall (0:Mat) A:=by simpa only [mem_closedBall,dist_zero_right] using inv
 have zp:(0:V₃)∈closedBall (0:V₃) 1:=mem_closedBall_self zero_le_one
 have ps:p∈closedBall (0:V₃) 1:=by simpa only [mem_closedBall,dist_zero_right] using (sl.le.trans (min_le_right _ _))
 have distP:dist (g⁻¹,(0:V₃)) (g⁻¹,p)<a:=by simpa only [dist_prod_same_left,dist_zero_left] using (sl.trans_le (min_le_left _ _))
 have d:=near (g⁻¹,0) ⟨gin,zp⟩ (g⁻¹,p) ⟨gin,ps⟩ distP
 rw [Real.dist_eq] at d
 have z:P (g⁻¹,0)= -(g⁻¹ 0 0):=by simp [P,c30rTod5SameInverseMatrixSlopeSquare]
 have right:=((le_abs_self _).trans_lt d)
 rw [z] at right
 change c/2≤P (g⁻¹,p)
 linarith only [clock,right]

/-- The literal fixed-alpha regraph identity and the chosen charged Gaussian
already identify every point that stays in its local receiving room. There is
no separate global height constant and no assumption on a different section. -/
theorem c30rTod6_each_small_physical_scale_of_this_fixed_alpha_roof_hits_its_own_uncut_section_directly_from_the_actual_clock_and_relabel
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph Q (ℝ×C))(P:StationaryFlow C)(l a:ℝ)
 (B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e P l)
 (target:e.target=Ioi a×ˢ(univ:Set C))(u:Q→ℝ)(b:ℝ)(ba:max a l<b)(h:ℝ×C→ℝ)
 (read:∀d>b,∀α:C,h (d,α)=orientedStationaryTime B.up 1*u
    (e.symm (d,P.eval (-h (d,α)) (B.Φ (α,-(Real.exp (-d)*h (d,α))))))):
 ∃η>0,∀i:C,∀ε∈Ioo (0:ℝ) η,let k:=chartAt Ω i
   let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
   let X:=originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε ∘ Ψ
   let v:=fun x:V₃=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
   let j:=actualGraphTiltedRepackImmersion v
   let q:=fun x:V₃=>e.symm (-Real.log (ε*x 0),P.eval (-(v x/ε)) (B.Φ (k.symm (x 1,x 2),-(x 0*v x))))
   ∀x:V₃,j x∈c30rTod5OriginalFixedAlphaCoordinateRoom k B.Φ (-1) ∩ (axisRead 1) ⁻¹' Ioo (1/4:ℝ) 4→
    X (j x)=(N.product (u (q x),q x)).val ∧ q x∈e.source:=by
 let η:=min (Real.exp (-b)/4) (B.η/(4*B.R))
 have ηp:0<η:=lt_min (by positivity) (div_pos B.ηp (mul_pos (by norm_num) B.Rp))
 refine ⟨η,ηp,?_⟩
 intro i ε he k Ψ X v j q x phys
 have xb:x 0∈Ioo (1/4:ℝ) 4:=phys.2
 let r:=ε*x 0
 let d:= -Real.log r
 let α:=k.symm (x 1,x 2)
 let β:=B.Φ (α,-(x 0*v x))
 let y:=P.eval (-(v x/ε)) β
 let σ:=orientedStationaryTime B.up 1
 have rr:0<r:=mul_pos he.1 ((by norm_num:0<(1/4:ℝ)).trans xb.1)
 have rb:r<Real.exp (-b):=(mul_lt_mul_of_pos_left xb.2 he.1).trans
    ((lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mp (he.2.trans_le (min_le_left _ _)))
 have late:b<d:=by dsimp only [d];have :=(Real.log_lt_iff_lt_exp rr).mpr rb;linarith
 have exp:Real.exp (-d)=r:=by simp only [d,neg_neg,Real.exp_log rr]
 have rat:v x/ε=h (d,α):=by change ε*h (d,α)/ε=_;field_simp [he.1.ne']
 have mult:x 0*v x=Real.exp (-d)*h (d,α):=by rw [exp];change x 0*(ε*h (d,α))=(ε*x 0)*h (d,α);ring
 have sr:h (d,α)=σ*u (q x):=by
    change h (d,α)=σ*u (e.symm (d,P.eval (-(v x/ε)) (B.Φ (α,-(x 0*v x)))))
    rw [rat,mult];exact read d late α
 have t₁:σ*u (q x)=v x/ε:=sr.symm.trans rat.symm
 have t₀:σ*ε*u (q x)=v x:=by have eq:=(eq_div_iff he.1.ne').mp t₁;linear_combination eq
 have move:P.eval (σ*u (q x)) y=β:=by rw [t₁];change P.eval (v x/ε) (P.eval (-(v x/ε)) β)=β;rw [←P.add,add_neg_cancel,P.zero]
 have ib:=phys.1.2
 change B.Φ (α,(-1)*(x 0*v x))∈k.source at ib
 rw [neg_one_mul] at ib
 have gp:B.Γ y*r∈Ioo (0:ℝ) B.η:=by
   refine ⟨mul_pos (B.boundΓ y).1 rr,?_⟩
   have er:= (lt_div_iff₀ (mul_pos (by norm_num:0<(4:ℝ)) B.Rp)).mp (he.2.trans_le (min_le_right _ _))
   have bound:B.Γ y*r≤B.R*(ε*4):=mul_le_mul (B.boundΓ y).2 (mul_le_mul_of_nonneg_left xb.2.le he.1.le) rr.le B.Rp.le
   exact bound.trans_lt (by nlinarith only [er])
 have out:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time
    N e B.J B.Γ B.Φ P σ l B.η B.invP B.invΦ B.commute B.flight B.event i ε (x 0) rr (u (q x)) y (move.symm ▸ ib)
    ((le_max_right _ _).trans_lt (ba.trans late)) gp
 change (N.product (u (q x),q x)).val=originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε
       (c30rTod5CanonicalTravelSlots.symm (σ*ε*u (q x),x 0,k (P.eval (σ*u (q x)) y))) at out
 rw [t₀,move] at out
 have formula:Ψ (j x)=c30rTod5CanonicalTravelSlots.symm (v x,x 0,k β):=by
   change c30rTod5CanonicalTravelSlots.symm (v x,x 0,k (B.Φ (α,(-1)*(x 0*v x))))=_
   rw [neg_one_mul]
 have qs:q x∈e.source:=e.map_target (show (d,y)∈e.target by rw [target];exact ⟨(le_max_left _ _).trans_lt (ba.trans late),mem_univ _⟩)
 change originalChargedScaledCorotatingEvent B.J i B.Γ B.Φ ε (Ψ (j x))=_ ∧ _
 rw [formula];exact ⟨out.symm,qs⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_single_original_inverse_clock_floor_pays_a_uniform_positive_pressure_for_every_small_measured_slope
#print axioms EMClassification.Tod4.c30rTod6_each_small_physical_scale_of_this_fixed_alpha_roof_hits_its_own_uncut_section_directly_from_the_actual_clock_and_relabel

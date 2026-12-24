import C30RSeatEndsOneEntireRealStationaryPeriodOfActualSmoothSignedFourDimensionalRoomsOpensOneGeometricTubeForEveryTimeAndKeepsEveryOriginalMetricAndMaxwellRowR4
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_FOUR_ORIGINAL_GAUSSIAN_NULL_COORDINATES_READ_THE_SIGNED_TRANSVERSE_EXPONENTIAL_RADIUS_AND_BOTH_HORIZON_LABELS_ON_A_RADIALLY_CONVEX_OPEN_ROOM_R2
import integration_tod3.RestActualNativeSpacetimeTensorPull
import TOD2_CORNER_GNC_ACTUAL_BASE_SCREEN_STATIONARITY_R3
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- No continuation or coordinate isometry of an angular chart is needed:
differentiating X(0,v,b)=V(v,e.symm b) in *each* tangible direction
pulls the original descended screen back by the derivative of e.symm.
This formula holds for all real v, including separated returns. -/
theorem every_two_tangential_columns_of_the_actual_zero_radius_exponential_read_the_same_intrinsic_screen_at_their_own_material_angle
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)
    (Γ:C→(ℝ×ℝ)→(ℝ×ℝ)→ℝ)
    (zero:∀s,J 0 s=V s)(sm:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel ∞ V)
    (gram:∀s,∀u v:ℝ×(ℝ×ℝ),H.g (V s) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V s u) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V s v)=Γ s.2 u.2 v.2):
    ∀y:C,let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ));let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
      ∀x:ℝ×(ℝ×ℝ),x.2∈e.target→PhysicalRegularAt X (0,x)→
      ∀u v:ℝ×(ℝ×ℝ),let D:=mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) e.symm x.2
        PhysicalPullbackAt H.g X (0,x) (0,u) (0,v)=Γ (e.symm x.2) (D u.2) (D v.2):=by
  intro y e E X x hx regular u v D
  let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let L:=𝓘(ℝ,ℝ×(ℝ×ℝ));let J₄:=𝓘(ℝ,E)
  let Z:=fun z:ℝ×(ℝ×ℝ)=>(z.1,e.symm z.2)
  let inc:(ℝ×(ℝ×ℝ))→L[ℝ]E:=(0: (ℝ×(ℝ×ℝ))→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ (ℝ×(ℝ×ℝ)))
  have ic:ContMDiff L J₄ ∞ inc:=contMDiff_iff_contDiff.mpr inc.contDiff
  have iD:mfderiv L J₄ inc x=inc:=by rw [mfderiv_eq_fderiv];exact inc.fderiv
  have fs:ContMDiffAt L RModel ∞ (Prod.fst:ℝ×(ℝ×ℝ)→ℝ) x:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have ss:ContMDiffAt L I ∞ (Prod.snd:ℝ×(ℝ×ℝ)→ℝ×ℝ) x:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have es:ContMDiffAt I I ∞ e.symm x.2:=(contMDiffOn_chart_symm (I:=I) (x:=y)).contMDiffAt (e.open_target.mem_nhds hx)
  have zs:ContMDiffAt L A ∞ Z x:=fs.prodMk (es.comp x ss)
  have dz(v:ℝ×(ℝ×ℝ)):mfderiv L A Z x v=(v.1,mfderiv I I e.symm x.2 v.2):=by
    have f:=mfderiv_prodMk (f:=(Prod.fst:ℝ×(ℝ×ℝ)→ℝ)) (g:=(e.symm ∘ (Prod.snd:ℝ×(ℝ×ℝ)→ℝ×ℝ))) (fs.mdifferentiableAt (by decide)) ((es.comp x ss).mdifferentiableAt (by decide))
    refine (DFunLike.congr_fun f v).trans (Prod.ext ?_ ?_)
    · change mfderiv L RModel (Prod.fst:ℝ×(ℝ×ℝ)→ℝ) x v=v.1
      rw [mfderiv_eq_fderiv,fderiv_fst];rfl
    · change mfderiv L I (e.symm∘Prod.snd) x v=_
      have chain := mfderiv_comp_apply (I:=L) (I':=I) (I'':=I)
        (f:=(Prod.snd:ℝ×(ℝ×ℝ)→ℝ×ℝ)) (g:=(e.symm:(ℝ×ℝ)→C)) x
        (es.mdifferentiableAt (by decide)) (ss.mdifferentiableAt (by decide)) v
      have col:mfderiv L I (Prod.snd:ℝ×(ℝ×ℝ)→ℝ×ℝ) x v=v.2:=by
        rw [mfderiv_eq_fderiv,fderiv_snd];rfl
      exact chain.trans (congrArg (mfderiv I I e.symm x.2) col)
  have maps:X∘inc=V∘Z:=funext (fun z=>zero (Z z))
  have a:=mfderiv_comp x (show MDifferentiableAt J₄ STModel X (inc x) from regular.1.mdifferentiableAt (by decide)) (ic.mdifferentiable (by decide) x)
  have b:=mfderiv_comp x (sm.mdifferentiable (by decide) (Z x)) (zs.mdifferentiableAt (by decide))
  rw [maps,b,iD] at a
  have col(v:ℝ×(ℝ×ℝ)):mfderiv J₄ STModel X (0,x) (0,v)=mfderiv A STModel V (Z x) (v.1,mfderiv I I e.symm x.2 v.2):=(DFunLike.congr_fun a v).symm.trans (congrArg (mfderiv A STModel V (Z x)) (dz v))
  change H.g (J 0 (Z x)) (mfderiv J₄ STModel X (0,x) (0,u)) (mfderiv J₄ STModel X (0,x) (0,v))=_
  rw [zero,col u,col v]
  exact gram (Z x) _ _

/-- Intrinsic time independence pays the *written* first derivative for
every actual time on this whole real zero sheet. Its equality along a
line is physical: the same two angular tangent vectors are measured using
the same material point e.symm b and the same angular derivative there. -/
theorem a_material_screen_on_the_same_true_Gaussian_sheet_has_zero_longitudinal_derivatives_in_both_of_its_written_angular_slots
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)
    (Γ:C→(ℝ×ℝ)→(ℝ×ℝ)→ℝ)
    (zero:∀s,J 0 s=V s)(sm:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel ∞ V)
    (gram:∀s,∀u v:ℝ×(ℝ×ℝ),H.g (V s) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V s u) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V s v)=Γ s.2 u.2 v.2)
    (y:C):
    let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ));let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
    let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
    ∀(T s δ:ℝ)(O:Set (ℝ×ℝ)),0<δ→IsOpen O→O⊆e.target→
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>g z i j) (K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))))→
      (∀b∈O,∀t:ℝ,PhysicalRegularAt X (0,t,b))→
      let W:=K ⁻¹' (Ioo (-δ) δ×ˢ((univ:Set ℝ)×ˢO))
      ∀z∈W,axisRead 1 z=0→∀i j:Ix4,i≠1→j≠1→chartPartial (fun a=>g a i j) z 0=0:=by
  intro e E X K g T s δ O ep oo eo gs regular W z hz zr i j ir jr
  let L:=𝓘(ℝ,E);let b:=(K z).2.2;let D:=mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) e.symm b
  let c:=Γ (e.symm b) (D (K (eAxis i)).2.2) (D (K (eAxis j)).2.2)
  let line:=fun t:ℝ=>z+t • eAxis 0
  obtain ⟨axes,_,wo,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart δ ep (univ×ˢO) (isOpen_univ.prod oo)
  have k₀:K (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (0:Ix4)
  have st(t:ℝ):K (line t)=(0,(K z).2.1+t,b):=by
    change K (z+t • eAxis 0)=_
    rw [map_add,map_smul,k₀]
    ext <;> simp [b,show (K z).1=0 from zr,smul_eq_mul]
  have tang(a:Ix4)(ar:a≠1):K (eAxis a)=(0,(K (eAxis a)).2):=Prod.ext ((congrArg (fun v:E=>v.1) (axes a)).trans (ite_eq_right ar)) rfl
  have ksm:MDifferentiable STModel L K:=mdifferentiable_iff_differentiable.mpr K.differentiable
  have written(t:ℝ):g (line t) i j=c:=by
    have reg:PhysicalRegularAt X (K (line t)):=by rw [st];exact regular b hz.2.2 _
    have d:=mfderiv_comp (line t) (reg.1.mdifferentiableAt (by decide)) (ksm (line t))
    have kd:mfderiv STModel L K (line t)=K:=by rw [mfderiv_eq_fderiv];exact K.fderiv
    rw [kd] at d
    have wr:g (line t) i j=PhysicalPullbackAt H.g X (K (line t)) (K (eAxis i)) (K (eAxis j)):=by
      change H.g (X (K (line t))) (mfderiv STModel STModel (X∘K) (line t) _) (mfderiv STModel STModel (X∘K) (line t) _)=_
      rw [d];rfl
    rw [wr,st,tang i ir,tang j jr]
    exact every_two_tangential_columns_of_the_actual_zero_radius_exponential_read_the_same_intrinsic_screen_at_their_own_material_angle H V J Γ zero sm gram y ((K z).2.1+t,b) (eo hz.2.2) (regular b hz.2.2 ((K z).2.1+t)) (K (eAxis i)).2 (K (eAxis j)).2
  have ld:HasDerivAt line (eAxis 0) 0:=by
    have hh:HasDerivAt (fun t:ℝ=>z+t • eAxis 0) (0+(1:ℝ) • eAxis 0) 0:=
      (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0))
    simpa only [zero_add,one_smul] using hh
  have lz:line 0=z:=by simp [line]
  have diff:DifferentiableAt ℝ (fun w=>g w i j) (line 0):=by rw [lz];exact (((gs i j) z hz).contDiffAt (wo.mem_nhds hz)).differentiableAt (by decide)
  have d:=diff.hasFDerivAt.comp_hasDerivAt 0 ld
  have cst:HasDerivAt (fun t=>g (line t) i j) 0 0:=(hasDerivAt_const (0:ℝ) c).congr_of_eventuallyEq (Eventually.of_forall written)
  simpa only [chartPartial,lz] using d.unique cst

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_two_tangential_columns_of_the_actual_zero_radius_exponential_read_the_same_intrinsic_screen_at_their_own_material_angle
#print axioms EMClassification.C30RSeatEnds.a_material_screen_on_the_same_true_Gaussian_sheet_has_zero_longitudinal_derivatives_in_both_of_its_written_angular_slots

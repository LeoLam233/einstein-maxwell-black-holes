import C30RSeatEndsTheActualPeriodicArmOfTheOriginalIncompleteEdgeHasOneSignedRoomOfAllTimesOnWhichItsPhysicalRadialMetricRowIsExactlyTheLogarithmicClockR6
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_FACTOR_R6
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- On the entire actual zero sheet, differentiating the true exponential
at zero tangentially gives precisely the differential of its initial
surface. A written angular reparametrization need not be linear or
isometric. It does not mix its directions into the time column. -/
theorem all_actual_tangential_writers_of_the_true_zero_radius_sheet_are_orthogonal_to_its_logarithmic_clock
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)
    (zero:∀v,J 0 v=V v)(sm:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel ∞ V)
    (null:∀v,∀u:ℝ×(ℝ×ℝ),H.g (V v) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V v (1,0)) (mfderiv (RModel.prod 𝓘(ℝ,ℝ×ℝ)) STModel V v u)=0):
    ∀y:C,let e:=chartAt (ℝ×ℝ) y;let E:=ℝ×(ℝ×(ℝ×ℝ));let X:=fun z:E=>J z.1 (z.2.1,e.symm z.2.2)
      ∀x:ℝ×(ℝ×ℝ),x.2∈e.target→PhysicalRegularAt X (0,x)→
      ∀u:ℝ×(ℝ×ℝ),PhysicalPullbackAt H.g X (0,x) (0,1,0) (0,u)=0:=by
  intro y e E X x hx regular u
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
  change H.g (J 0 (Z x)) (mfderiv J₄ STModel X (0,x) (0,1,0)) (mfderiv J₄ STModel X (0,x) (0,u))=0
  rw [zero,col (1,0),col u]
  change H.g _ (mfderiv A STModel V _ ((1:ℝ),mfderiv I I e.symm x.2 0)) _=0
  rw [map_zero];exact null _ _

/-- The coefficients below are *defined* by the original g in this same
all-time Gaussian source. Each coefficient really is smooth across r=0
and periodic before any corner is completed. -/
def OriginalPeriodicGaussianRadialFactors (g:Cov2)(T:ℝ)(W:Set SpaceTimeModel):Prop:=
  let f:=gncActualNormalizedRadialQuotient (fun z=>g z 0 0)
  let h₁:=gncActualNormalizedRadialQuotient (fun z=>g z 0 2)
  let h₂:=gncActualNormalizedRadialQuotient (fun z=>g z 0 3)
  ContDiffOn ℝ ∞ f W ∧ ContDiffOn ℝ ∞ h₁ W ∧ ContDiffOn ℝ ∞ h₂ W ∧
    EqOn (gncActualRadialMetric f h₁ h₂ (fun z=>g z 2 2) (fun z=>g z 2 3) (fun z=>g z 3 3)) g W ∧
    (∀z∈W,axisRead 1 z=0→f z=chartPartial (fun x=>g x 0 0) z 1 ∧
      h₁ z=chartPartial (fun x=>g x 0 2) z 1 ∧ h₂ z=chartPartial (fun x=>g x 0 3) z 1) ∧
    ∀z∈W,f (z+T • eAxis 0)=f z ∧ h₁ (z+T • eAxis 0)=h₁ z ∧ h₂ (z+T • eAxis 0)=h₂ z

theorem the_actual_radially_convex_periodic_electrovac_source_has_its_own_three_physical_smooth_radial_metric_factors_and_the_true_axis_values
    (H:ClassificationInput (M:=M) (S:=S))(X:(ℝ×(ℝ×(ℝ×ℝ)))→M)(T s η:ℝ)(ep:0<η)(O:Set (ℝ×ℝ))(oo:IsOpen O)
    (pde:PhysicalPeriodicEinsteinMaxwellGaussianTube H X T s η O)
    (reg:∀r∈Ioo (-η) η,∀y∈O,∀t:ℝ,PhysicalRegularAt X (r,t,y))
    (rad:∀r∈Ioo (-η) η,∀y∈O,∀t:ℝ,∀v:ℝ×(ℝ×(ℝ×ℝ)),PhysicalPullbackAt H.g X (r,t,y) v (1,0)=v.2.1)
    (zero:∀y∈O,∀t:ℝ,∀u:ℝ×(ℝ×ℝ),PhysicalPullbackAt H.g X (0,t,y) (0,1,0) (0,u)=0):
    let K:=actualSingleNullCollarRead;let g:=restMassActualNativeSpacetimeTensorPull (X∘K) H.g
    let W:=K ⁻¹' (Ioo (-η) η×ˢ((univ:Set ℝ)×ˢO))
    OriginalPeriodicGaussianRadialFactors g T W:=by
  intro K g W
  let E:=ℝ×(ℝ×(ℝ×ℝ));let L:=𝓘(ℝ,E)
  obtain ⟨wo,seg,all,_,gc,_,sy,_,_,per⟩:=pde
  obtain ⟨axes,_,_,_⟩:=the_native_reading_of_velocity_radius_and_both_generator_labels_gives_a_genuine_radially_convex_open_room_for_the_same_gaussian_null_chart η ep (univ×ˢO) (isOpen_univ.prod oo)
  have a₁:K (eAxis 1)=((1:ℝ),(0:ℝ×(ℝ×ℝ))):=by
    have h:actualSingleNullCollarRead (eAxis 1)=((1:ℝ),(0:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (1:Ix4)
    exact h.trans rfl
  have a₀:K (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ×ℝ)):=by
    have h:actualSingleNullCollarRead (eAxis 0)=((0:ℝ),(1:ℝ),(0:ℝ),(0:ℝ)):=by simpa using axes (0:Ix4)
    exact h.trans rfl
  have km:ContMDiff STModel L ∞ K:=contMDiff_iff_contDiff.mpr K.contDiff
  have val(z)(hz:z∈W)(i j:Ix4):g z i j=PhysicalPullbackAt H.g X (K z) (K (eAxis i)) (K (eAxis j)):=by
    have kp:mfderiv STModel L K z=K:=by rw [mfderiv_eq_fderiv];exact K.fderiv
    have xs:=reg (K z).1 hz.1 (K z).2.2 hz.2.2 (K z).2.1
    have D:=mfderiv_comp z (xs.1.mdifferentiableAt (by decide)) (km.mdifferentiable (by decide) z)
    rw [kp] at D
    change H.g (X (K z)) (mfderiv STModel STModel (X∘K) z (eAxis i)) (mfderiv STModel STModel (X∘K) z (eAxis j))=_
    rw [D];rfl
  have rr(z)(hz:z∈W)(i:Ix4):g z i 1=if i=0 then 1 else 0:=by
    rw [val z hz i 1,a₁,rad _ hz.1 _ hz.2.2]
    exact congrArg (fun x:E=>x.2.1) (axes i)
  have zz(z)(hz:z∈W)(zr:axisRead 1 z=0)(i:Ix4)(hi:i≠1):g z 0 i=0:=by
    have base:K z=(0,(K z).2):=Prod.ext zr rfl
    have iv:K (eAxis i)=(0,(K (eAxis i)).2):=Prod.ext ((congrArg (fun u:E=>u.1) (axes i)).trans (ite_eq_right hi)) rfl
    rw [val z hz 0 i,a₀,base,iv];exact zero _ hz.2.2 _ _
  have sym(z)(_:z∈W)(i j:Ix4):g z i j=g z j i:=congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B j i) (sy z)
  obtain ⟨cf,c1,c2,representation,edge⟩:=gnc_actual_original_physical_metric_gets_smooth_radial_factors g W wo gc seg sym rr zz
  have pp(i:Ix4):∀z∈W,gncActualNormalizedRadialQuotient (fun z=>g z 0 i) (z+T • eAxis 0)=gncActualNormalizedRadialQuotient (fun z=>g z 0 i) z:=
    gnc_actual_same_radial_factor_is_periodic _ W wo (gc 0 i) T (fun z hz=>all z hz T) (fun z hz=>congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B 0 i) (per z hz).1) seg
  exact ⟨cf,c1,c2,representation,edge,fun z hz=>⟨pp 0 z hz,pp 2 z hz,pp 3 z hz⟩⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_actual_tangential_writers_of_the_true_zero_radius_sheet_are_orthogonal_to_its_logarithmic_clock
#print axioms EMClassification.C30RSeatEnds.the_actual_radially_convex_periodic_electrovac_source_has_its_own_three_physical_smooth_radial_metric_factors_and_the_true_axis_values

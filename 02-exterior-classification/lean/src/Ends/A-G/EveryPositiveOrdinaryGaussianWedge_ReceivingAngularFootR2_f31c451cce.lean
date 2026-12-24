import C30RSeatEndsTheTwoActualOrdinaryGaussianReceivingRoomsReadTheirOneOriginalCanonicalFourTensorOnTheirSharedPositiveWedgeAndAtItsSignedAxisR2
import C30RSeatEndsTheGenuineSignedOrdinaryGaussianAtItsNativeOriginalAngleHasTheWholeStrictTwoNormalAndPositiveSharpAngularFormAsAnActualBilinearTensorR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "C₄" => c30rTod5CanonicalTravelSlots
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]


local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable [IsManifold PC ∞ C]

private theorem realCoordinateChange (i k y:C)(a:y∈(chartAt Ω i).source)(b:y∈(chartAt Ω k).source):
    DifferentiableAt ℝ ((chartAt Ω k)∘(chartAt Ω i).symm) ((chartAt Ω i) y):=by
 let A:=chartAt Ω i
 let B:=chartAt Ω k
 have f:ContMDiffAt PC PC ∞ A.symm (A y):=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (A.open_target.mem_nhds (A.map_source a))
 have owns:A.symm (A y)∈B.source:=by rw [A.left_inv a];exact b
 have h:ContMDiffAt PC PC ∞ B (A.symm (A y)):=(contMDiffOn_chart (I:=PC) (x:=k)).contMDiffAt (B.open_source.mem_nhds owns)
 have comp := h.comp (f:=A.symm) (A y) f
 exact (contMDiffAt_iff_contDiffAt.mp comp).differentiableAt (by simp)

theorem the_true_physical_signed_ordinary_horizon_screen_transports_to_every_angular_foot_of_its_own_receiving_room_without_a_second_chosen_cap_or_an_external_positive_metric
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J:ℝ→ℝ×C→M)(κ T₀:ℝ)
 (A:∀i:C,ActualNativeGaussianFermiWriter H J κ T₀ i)(R:∀i,OriginalCountedSignedSharpOrdinaryRoom Q adm (A i))
 (i:C)(T:Set Ω)(admit:∀x∈T,x∈(chartAt Ω i).target ∧ (chartAt Ω i).symm x∈(R i).near):
 let signed:=fun (s:ℝ)(x:Ω)=>(R i).g s (c30rTod5LiftArmScreen x)
 (∀s∈Icc (0:ℝ) 1,∀x∈T,ContDiffAt ℝ ∞ (fun u:ℝ×Ω=>signed u.1 u.2) (s,x)) ∧
 ∀s∈Icc (0:ℝ) 1,∀x∈T,∃h>0,∃B:Bil,(∀a b:Ω,B a b=B b a) ∧ (∀a:Ω,a≠0→0<B a a) ∧
     ∀k j:Ix4,signed s x k j=h/2*(eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)+B (eAxis k 2,eAxis k 3) (eAxis j 2,eAxis j 3):=by
 intro signed
 let lift:=c30rTod5LiftArmScreen
 have ls:ContDiff ℝ ∞ lift:=contDiff_fst.smul contDiff_const |>.add (contDiff_snd.smul contDiff_const)
 constructor
 · intro s ss x xx
   obtain ⟨tar,hx⟩:=admit x xx
   have got:lift x∈(R i).K:=by simpa only [lift,(chartAt Ω i).right_inv tar] using (R i).cast_foot ((chartAt Ω i).symm x) hx
   have live:lift x∈(R i).O:=by simpa only [zero_smul,add_zero] using (R i).inside _ got 0 ⟨le_rfl,(R i).pos.le⟩
   have φ:ContDiff ℝ ∞ (fun w:ℝ×Ω=>(w.1,lift w.2)):=contDiff_fst.prodMk (ls.comp contDiff_snd)
   apply contDiffAt_pi.mpr;intro k;apply contDiffAt_pi.mpr;intro l
   exact ((R i).signed s ss _ live k l).comp (f:=fun w:ℝ×Ω=>(w.1,lift w.2)) (s,x) φ.contDiffAt
 · intro s ss x xx
   obtain ⟨tar,hx⟩:=admit x xx
   let a:=chartAt Ω i
   let y:=a.symm x
   let b:=chartAt Ω y
   have ya:y∈a.source:=(R i).chart hx
   have yb:y∈b.source:=mem_chart_source Ω y
   have backAt:a y=x:=a.right_inv tar
   let f:=b∘a.symm
   let g:=a∘b.symm
   have fs:DifferentiableAt ℝ f (a y):=realCoordinateChange i y y ya yb
   have ks:DifferentiableAt ℝ g (b y):=realCoordinateChange y i y yb ya
   have f0:f (a y)=b y:=congrArg b (a.left_inv ya)
   have kd:DifferentiableAt ℝ g (f (a y)):=f0.symm ▸ ks
   have back:g∘f=ᶠ[𝓝 (a y)]id:=by
     have ac:ContinuousAt (a.symm:Ω→C) (a y):=a.continuousAt_symm (a.map_source ya)
     have nb:b.source∈𝓝 (a.symm (a y)):=by rw [a.left_inv ya];exact b.open_source.mem_nhds yb
     filter_upwards [a.open_target.mem_nhds (a.map_source ya),ac.preimage_mem_nhds nb] with w wt wb
     change a (b.symm (b (a.symm w)))=w
     rw [b.left_inv wb,a.right_inv wt]
   let D:=fderiv ℝ f (a y)
   have comp:(fderiv ℝ g (f (a y))).comp D=ContinuousLinearMap.id ℝ Ω:=by
     calc
      _=fderiv ℝ (g∘f) (a y):=(kd.hasFDerivAt.comp _ fs.hasFDerivAt).fderiv.symm
      _=fderiv ℝ id (a y):=back.fderiv_eq
      _= _:=fderiv_id
   have nz(u:Ω)(hu:u≠0):D u≠0:=by
     intro eq
     have idu:(fderiv ℝ g (f (a y))) (D u)=u:=congrArg (fun L:Ω→L[ℝ]Ω=>L u) comp
     rw [eq,map_zero] at idu;exact hu idu.symm
   let orig:=the_genuine_ordinary_two_axis_signed_canonical_metric_at_its_own_physical_label_has_a_strict_positive_screen_and_a_single_positive_double_normal_coefficient_as_an_actual_bilinear_form H adm Q J κ T₀ y (A y) (R y) s ss
   dsimp only at orig
   let c:=c30rTod5LiftArmScreen (b y)
   let γ:=c30rTod5GenuineMixedLimitingAngularGram (A y).G (b y)
   let Y:=physicalSharpArmAxis ((R y).vel c)
   let h:=actualAngularCapCanonicalFactor s (γ Y Y) ((R y).electric c) ((R y).magnetic c) ((R y).twist c)
   let B:Bil:=h • c30rTod5NativeSharpEndScreen γ Y (actualAngularCapJitter s)
   refine ⟨h,orig.1,B.bilinearComp D D,(fun u v => orig.2.1 (D u) (D v)),(fun u hu=>orig.2.2.1 (D u) (nz u hu)),?_⟩
   intro k j
   have trans:=the_original_canonical_four_tensor_on_two_ordinary_Gaussian_material_charts_recharts_at_every_true_joint_angular_foot_by_the_actual_two_normal_and_two_angular_columns H adm Q J κ T₀ (A i) (A y) (R i) (R y) y hx (R y).center fs s ss (eAxis k) (eAxis j)
   rw [chartB_axes] at trans
   have idu:=orig.2.2.2 (actualMixedBothNormalAngularColumn D (eAxis k)) (actualMixedBothNormalAngularColumn D (eAxis j))
   change (R i).g s (c30rTod5LiftArmScreen (a y)) k j=_ at trans
   change (R i).g s (c30rTod5LiftArmScreen x) k j=_
   rw [←backAt];exact trans.trans idu
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_physical_signed_ordinary_horizon_screen_transports_to_every_angular_foot_of_its_own_receiving_room_without_a_second_chosen_cap_or_an_external_positive_metric

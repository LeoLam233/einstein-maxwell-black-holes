import C30RSeatEndsTheInverseCorotatingCoordinatesOfTheActualExtremeSwitchHaveTheirExactPhysicalAngularKillingDerivativeAtEveryOriginalTimeAndEveryTrueRatioR2
import C30RSeatEndsAllOriginalChargedHorizonAngularGramsReadOneGenuineIntrinsicTangentMetricOnTheirOwnTrueGaussianScreen
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ContinuousLinearMap Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]

private theorem actualSmoothRimAngleLeftInverse
   (a:OpenPartialHomeomorph C Ω)(x:C)(xs:x∈a.source)
   (f:ContMDiffAt PC PC ∞ a x)(b:ContMDiffAt PC PC ∞ a.symm (a x))(v:TangentSpace PC x):
   mfderiv PC PC a.symm (a x) (mfderiv PC PC a x v)=v:=by
 have g: (a.symm ∘ (a:C→Ω))=ᶠ[𝓝 x] id:=by
   filter_upwards [a.open_source.mem_nhds xs] with y hy using a.left_inv hy
 have z:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(a.symm:Ω→C)) (f:=(a:C→Ω)) x
     (b.mdifferentiableAt (by simp)) (f.mdifferentiableAt (by simp)) v
 rw [g.mfderiv_eq,mfderiv_id] at z
 exact z.symm

/-- Take the actual derivative at old time q, including arbitrarily
large q. The inverse of the physical receiving chart cancels it down to
the genuine tangent pushforward of P, so that both the intrinsic Gram
and the original corotating velocity transport in the same chart. -/
theorem the_actual_chart_derivative_on_the_extreme_cap_transports_its_own_stationary_screen_and_spatial_rotation_at_every_old_time
 (P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (a b:OpenPartialHomeomorph C Ω)
 (af:ContMDiffOn PC PC ∞ a a.source)(ab:ContMDiffOn PC PC ∞ a.symm a.target)
 (bf:ContMDiffOn PC PC ∞ b b.source)(bb:ContMDiffOn PC PC ∞ b.symm b.target)
 (q:ℝ)(z:Ω)(az:z∈a.target)(bz:P.eval q (a.symm z)∈b.source)
 (g:∀x:C,TangentSpace PC x→TangentSpace PC x→ℝ)(W:∀x:C,TangentSpace PC x)
 (isom:∀u v:TangentSpace PC (a.symm z),g (P.eval q (a.symm z))
    (mfderiv PC PC (P.eval q) (a.symm z) u) (mfderiv PC PC (P.eval q) (a.symm z) v)=g (a.symm z) u v)
 (carry:mfderiv PC PC (P.eval q) (a.symm z) (W (a.symm z))=W (P.eval q (a.symm z))):
 let x:=a.symm z;let y:=P.eval q x
 let J:=fderiv ℝ (fun v:Ω=>b (P.eval q (a.symm v))) z
 let da:=mfderiv PC PC a.symm z;let db:=mfderiv PC PC b.symm (b y)
 (∀v:Ω,db (J v)=mfderiv PC PC (P.eval q) x (da v)) ∧
 (∀v v':Ω,g y (db (J v)) (db (J v'))=g x (da v) (da v')) ∧
 J (mfderiv PC PC a x (W x))=mfderiv PC PC b y (W y):=by
 intro x y J da db
 have ax:x∈a.source:=a.map_target az
 have ay:a x=z:=a.right_inv az
 have ah:ContMDiffAt PC PC ∞ a.symm z:=ab.contMDiffAt (a.open_target.mem_nhds az)
 have ah':ContMDiffAt PC PC ∞ a x:=af.contMDiffAt (a.open_source.mem_nhds ax)
 have bh:ContMDiffAt PC PC ∞ b y:=bf.contMDiffAt (b.open_source.mem_nhds bz)
 have bh':ContMDiffAt PC PC ∞ b.symm (b y):=bb.contMDiffAt (b.open_target.mem_nhds (b.map_source bz))
 have ph:ContMDiffAt PC PC ∞ (P.eval q) x:=(flow (q,x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
 have ja(v:Ω): J v=mfderiv PC PC b y (mfderiv PC PC (P.eval q) x (da v)):=by
   let f:=P.eval q ∘ (a.symm:Ω→C)
   have hF:MDifferentiableAt PC PC f z:=(ph.comp z ah).mdifferentiableAt (by simp)
   have hB:MDifferentiableAt PC PC (b:C→Ω) (f z):=bh.mdifferentiableAt (by simp)
   have hA:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=P.eval q) (f:=(a.symm:Ω→C)) z
     (ph.mdifferentiableAt (by simp)) (ah.mdifferentiableAt (by simp)) v
   calc
    J v=mfderiv PC PC ((b:C→Ω)∘f) z v:=by rw [mfderiv_eq_fderiv];rfl
    _=mfderiv PC PC (b:C→Ω) (f z) (mfderiv PC PC f z v):=
       mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) (g:=(b:C→Ω)) (f:=f) z hB hF v
    _=mfderiv PC PC b y (mfderiv PC PC (P.eval q) x (da v)):=congrArg (fun w:Ω=>mfderiv PC PC (b:C→Ω) y w) hA
 have one(v:Ω):db (J v)=mfderiv PC PC (P.eval q) x (da v):=by
   rw [ja];exact actualSmoothRimAngleLeftInverse b y bz bh bh' _
 refine ⟨one,fun v v'=>by rw [one,one];exact isom _ _,?_⟩
 rw [ja]
 have iz:da (mfderiv PC PC a x (W x))=W x:=by
   have cz:ContMDiffAt PC PC ∞ a.symm (a x):=by rw [ay];exact ah
   have zz:=actualSmoothRimAngleLeftInverse a x ax ah' cz (W x)
   exact (congrArg (fun u:Ω=>mfderiv PC PC (a.symm:Ω→C) u ((mfderiv PC PC (a:C→Ω) x) (W x))) ay).symm.trans zz
 rw [iz,carry]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_chart_derivative_on_the_extreme_cap_transports_its_own_stationary_screen_and_spatial_rotation_at_every_old_time

import C30RSeatSpin.OriginalPhysicalTheTruePositiveAttachedPointRecoversItsExactSameRegularOriginalOrbitBeforeItsSignedGaussPullR2
import C30RSeatSpin.OriginalPhysicalTheSameRegisteredPositiveEndDrawsItsRegularCollarAndKeepsEveryActualLocalPhysicalReader

/-! The original real positive point of one signed graph is read from
the inverse of the already constructed whole regular end collar.
The signed room extends across the genuine zero coordinate; shrinking
its radial coordinate and its angular ball does not choose a new roof. -/
namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open Tod3.SpinObstruction.C30RSeatSpin EMClassification.C30RSeatEnds
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "R₀" => (ℝ×Ω)
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

private theorem tod2CoshBoundOnlyForTheActualRegularInverse (u:ℝ):1≤Real.cosh u:=by
  let a:=Real.exp u
  let b:=Real.exp (-u)
  have ab:a*b=1:=by
    change Real.exp u*Real.exp (-u)=1
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have eq:(a-1)^2*b=a+b-2:=by
    calc
      _=a*(a*b)+b-2*(a*b):=by ring
      _=_:=by rw [ab,mul_one,mul_one]
  have p:0≤a+b-2:=eq ▸ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [Real.cosh_eq]
  change 1≤(a+b)/2
  linarith only [p]

theorem c30rTod2_the_same_actual_small_signed_product_reads_the_exact_original_positive_events_from_its_whole_regular_collar
    (N:RestActualOriginalPhysicalEndReceipt H τ)(w:Q→ℝ)
    (e reg:OpenPartialHomeomorph Q (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
    (κ μ ν sign B d c δ:ℝ)(cp:0<c)(δp:0<δ)(sg:sign^2=1)
    (h inv:ℝ×Y→ℝ)(v:R₀→ℝ)(sRoof:V→ℝ)
    (X:E→M)(raw:Opens E)(U:Set V)(Uo:IsOpen U)(K:Opens Ω)(y:Y)
    (yK:k y∈K)(zc:c30rTod6ActualRegularAngularPoint (0,k y)∈U)
    (root:∀p∈Ioo (0:ℝ) d×ˢ(univ:Set Y),∀t∈Icc (-B) B,
      t=sign*w (e.symm (-Real.log p.1,act.eval (-t) p.2))↔t=h p)
    (rev:∀p∈Ioo (0:ℝ) c×ˢ(univ:Set Y),
      (inv p,p.2)∈Ioo (0:ℝ) d×ˢ(univ:Set Y) ∧
      inv p*Real.cosh (κ*h (inv p,p.2))=p.1 ∧
      reg.symm p=e.symm (-Real.log (inv p),act.eval (-h (inv p,p.2)) p.2)):
    let C:=c30rTod6PhysicalNullRelabel μ ν
    let Yp:=c30rTod6ActualRegularAngularPoint
    let J:=actualStationaryGraphWrittenInclusion sRoof
    let clock:=fun p:R₀=>κ*v p
    let loc:=fun p:R₀=>e.symm (-Real.log p.1,act.eval (-v p) (k.symm p.2))
    (∀p∈Ioo (0:ℝ) δ×ˢ(K:Set Ω),
      p.2∈k.target ∧ |v p|≤B ∧ sign*v p=w (loc p) ∧
      sRoof (Yp (c30rTod6MovingTrueRindlerSpace clock p))=p.1*Real.sinh (clock p) ∧
      C (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (c30rTod6MovingTrueRindlerSpace clock p)))∈
        c30rTod6GenuineTwoOpenPositiveAxes raw ∧
      X (C (actualAxisRepack.symm (c30rTod6MovingTrueRindlerTime clock p,Yp (c30rTod6MovingTrueRindlerSpace clock p))))=
        (N.product (w (loc p),loc p)).val) →
    ∃a:ℝ,0<a ∧ a≤c ∧ ∃S₀:Opens Ω,k y∈S₀ ∧ (S₀:Set Ω)⊆K ∧ (S₀:Set Ω)⊆k.target ∧ Convex ℝ (S₀:Set Ω) ∧
      ∀p∈Ioo (-a) a×ˢ(S₀:Set Ω),Yp p∈U ∧
        (0<p.1→
          let q:=reg.symm (p.1,k.symm p.2)
          C (J (Yp p))∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
          X (C (J (Yp p)))=(N.product (w q,q)).val):=by
  intro C Yp J clock loc localRead
  have cy:Continuous Yp:=by
    change Continuous (fun p:R₀=>p.1•endUnitAxis 0+p.2.1•endUnitAxis 1+p.2.2•endUnitAxis 2)
    fun_prop
  let D:Set R₀:=Yp ⁻¹' U ∩ Prod.snd ⁻¹' (K:Set Ω)
  have Do:IsOpen D:=(Uo.preimage cy).inter (K.isOpen.preimage continuous_snd)
  have here:(0,k y)∈D:=⟨zc,yK⟩
  obtain ⟨l,lp,room⟩:=Metric.isOpen_iff.mp Do (0,k y) here
  let S₀:Opens Ω:=⟨ball (k y) l,isOpen_ball⟩
  have Dmem(s:ℝ)(z:Ω)(hs:|s|<l)(hz:z∈S₀):(s,z)∈D:=by
    apply room
    change max (dist s (0:ℝ)) (dist z (k y))<l
    exact max_lt (by simpa only [Real.dist_eq,sub_zero] using hs) hz
  have ks:(S₀:Set Ω)⊆K:=fun z hz=>(Dmem 0 z (by simpa only [abs_zero] using lp) hz).2
  have kt:(S₀:Set Ω)⊆k.target:=by
    intro z hz
    exact (localRead (δ/2,z) ⟨⟨half_pos δp,half_lt_self δp⟩,ks hz⟩).1
  let a:=min l (min c δ)
  have ap:0<a:=lt_min lp (lt_min cp δp)
  have ac:a≤c:=(min_le_right _ _).trans (min_le_left _ _)
  have ad:a≤δ:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,ap,ac,S₀,mem_ball_self lp,ks,kt,convex_ball _ _,?_⟩
  intro p hp
  have placed:p∈D:=Dmem p.1 p.2 ((abs_lt.mpr hp.1).trans_le (min_le_left _ _)) hp.2
  refine ⟨placed.1,?_⟩
  intro pos
  let b:ℝ×Y:=(p.1,k.symm p.2)
  have rb:b∈Ioo (0:ℝ) c×ˢ(univ:Set Y):=⟨⟨pos,hp.1.2.trans_le ac⟩,mem_univ _⟩
  obtain ⟨vA,radial,back⟩:=rev b rb
  let r:=inv b
  have rp:0<r:=vA.1.1
  have le:r≤p.1:=by
    calc
      r=r*1:=(mul_one r).symm
      _≤r*Real.cosh (κ*h (r,b.2)):=mul_le_mul_of_nonneg_left (tod2CoshBoundOnlyForTheActualRegularInverse _) rp.le
      _=p.1:=radial
  let z:R₀:=(r,p.2)
  have readz:=localRead z ⟨⟨rp,le.trans_lt (hp.1.2.trans_le ad)⟩,ks hp.2⟩
  obtain ⟨_,hB,sgv,roof,rawz,event⟩:=readz
  have sgv':sign*v z=w (e.symm (-Real.log r,act.eval (-v z) b.2)):=sgv
  obtain ⟨_,same⟩:=c30rTod2_the_true_inverse_regular_radius_and_same_bounded_physical_meridian_necessarily_read_the_already_selected_height
    e act.eval w κ sign B sg h r p.1 b.2 (v z) rp radial (root (r,b.2) vA) (abs_le.mp hB) sgv'
  have space:c30rTod6MovingTrueRindlerSpace clock z=p:=by
    apply Prod.ext
    · change r*Real.cosh (κ*v z)=p.1
      rw [same]
      exact radial
    · rfl
  have re:J (Yp p)=actualAxisRepack.symm
      (c30rTod6MovingTrueRindlerTime clock z,Yp (c30rTod6MovingTrueRindlerSpace clock z)):=by
    rw [space] at roof ⊢
    change actualAxisRepack.symm (sRoof (Yp p),Yp p)=
      actualAxisRepack.symm (r*Real.sinh (clock z),Yp p)
    rw [roof]
  have qeq:loc z=reg.symm b:=by
    change e.symm (-Real.log r,act.eval (-v z) b.2)=reg.symm b
    rw [same,back]
  rw [re]
  exact ⟨rawz,event.trans (congrArg (fun q:Q=>(N.product (w q,q)).val) qeq)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_small_signed_product_reads_the_exact_original_positive_events_from_its_whole_regular_collar
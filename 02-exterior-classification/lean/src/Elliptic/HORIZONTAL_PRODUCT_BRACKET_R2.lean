import TOD4_REAL_GRAPH_CONORMAL
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! C30R horizontal distribution in a genuine stationary product
chart. The whole derivative of both lifted vector fields is retained;
all terms with a time derivative vanish because the coefficients
are basic, not by a later Θ-period assumption. -/
namespace EMClassification.Tod4
open Function Set
open scoped Topology Manifold
noncomputable section

abbrev HorizontalProduct := ℝ × SpaceModel
abbrev SpatialOneSlots := SpaceModel → Ix3 → ℝ

def horizontalSpatialAxis (i : Ix3) : SpaceModel :=
  WithLp.toLp 2 (fun j : Ix3 => if j=i then 1 else 0)

def horizontalProductGenerator (a : ℝ) (_ : HorizontalProduct) : HorizontalProduct := (a,0)

def horizontalProductLift (a : ℝ) (α : SpatialOneSlots) (i : Ix3) (p : HorizontalProduct) :
    HorizontalProduct := (a*α p.2 i,horizontalSpatialAxis i)

def writtenProductBracket (U V : HorizontalProduct → HorizontalProduct) (p : HorizontalProduct) :
    HorizontalProduct := fderiv ℝ V p (U p) - fderiv ℝ U p (V p)

def spatialWrittenCurl (α : SpatialOneSlots) (x : SpaceModel) (i j : Ix3) : ℝ :=
  fderiv ℝ (fun y => α y j) x (horizontalSpatialAxis i) -
    fderiv ℝ (fun y => α y i) x (horizontalSpatialAxis j)

theorem horizontalProductLift_actualDerivative (a : ℝ) (α : SpatialOneSlots)
    (i : Ix3) (p u : HorizontalProduct)
    (hA : DifferentiableAt ℝ (fun y => α y i) p.2) :
    fderiv ℝ (horizontalProductLift a α i) p u = (a*fderiv ℝ (fun y => α y i) p.2 u.2,0) := by
  let D : SpaceModel →L[ℝ] ℝ := fderiv ℝ (fun y => α y i) p.2
  let S := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  have h := (hA.hasFDerivAt.comp p S.hasFDerivAt).const_mul a
  have hd : HasFDerivAt (horizontalProductLift a α i)
      ((a • D.comp S).prod (0 : HorizontalProduct →L[ℝ] SpaceModel)) p :=
    h.prodMk (hasFDerivAt_const (horizontalSpatialAxis i) p)
  rw [hd.fderiv]
  rfl

theorem horizontalProductBracket_actual (a : ℝ) (α : SpatialOneSlots)
    (i j : Ix3) (p : HorizontalProduct)
    (hA : ∀ k, DifferentiableAt ℝ (fun y => α y k) p.2) :
    writtenProductBracket (horizontalProductGenerator a) (horizontalProductLift a α i) p = 0 ∧
    writtenProductBracket (horizontalProductLift a α i) (horizontalProductLift a α j) p =
      spatialWrittenCurl α p.2 i j • horizontalProductGenerator a p := by
  unfold writtenProductBracket
  constructor
  · rw [horizontalProductLift_actualDerivative a α i p _ (hA i)]
    rw [show horizontalProductGenerator a = (fun _ : HorizontalProduct => (a,(0:SpaceModel))) from rfl]
    simp [horizontalProductLift]
  · rw [horizontalProductLift_actualDerivative a α j p _ (hA j),
      horizontalProductLift_actualDerivative a α i p _ (hA i)]
    apply Prod.ext
    · change a*fderiv ℝ (fun y => α y j) p.2 (horizontalSpatialAxis i) -
        a*fderiv ℝ (fun y => α y i) p.2 (horizontalSpatialAxis j) =
          spatialWrittenCurl α p.2 i j*a
      unfold spatialWrittenCurl
      ring
    · simp [horizontalProductGenerator]

def horizontalPrescription (a : ℝ) (P W : SpatialOneSlots) : SpatialOneSlots :=
  fun x i => (P x i-W x i)/a

theorem horizontalCurvature_choiceFree (a : ℝ) (ha : a ≠ 0)
    (P W : SpatialOneSlots) (x : SpaceModel) (i j : Ix3)
    (hP : ∀ k, DifferentiableAt ℝ (fun y => P y k) x)
    (hW : ∀ k, DifferentiableAt ℝ (fun y => W y k) x) :
    a*spatialWrittenCurl (horizontalPrescription a P W) x i j =
      spatialWrittenCurl P x i j - spatialWrittenCurl W x i j := by
  have h (j : Ix3) (u : SpaceModel) :
      fderiv ℝ (fun y => horizontalPrescription a P W y j) x u =
        (fderiv ℝ (fun y => P y j) x u-fderiv ℝ (fun y => W y j) x u)/a := by
    have hD := (hP j).hasFDerivAt.sub (hW j).hasFDerivAt
    change fderiv ℝ (fun y => (P y j - W y j)/a) x u = _
    rw [show (fun y => (P y j - W y j)/a) =
      (fun y => a⁻¹*(P y j - W y j)) from (funext (fun y => by simp [div_eq_mul_inv,mul_comm]))]
    have hD' : HasFDerivAt (fun y => a⁻¹*(P y j-W y j))
        (a⁻¹ • (fderiv ℝ (fun y => P y j) x-fderiv ℝ (fun y => W y j) x)) x := by
      simpa only [Pi.sub_apply] using hD.const_mul a⁻¹
    rw [hD'.fderiv]
    simp only [smul_apply,sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  unfold spatialWrittenCurl
  rw [h,h]
  field_simp
  ring

def actualBasicTimeChange (ζ : SpaceModel → ℝ) (p : HorizontalProduct) : HorizontalProduct :=
  (p.1+ζ p.2,p.2)

theorem actualBasicTimeChange_lift (ζ : SpaceModel → ℝ) (a : ℝ)
    (α β : SpatialOneSlots) (p : HorizontalProduct) (i : Ix3)
    (hζ : DifferentiableAt ℝ ζ p.2)
    (hCoherence : a*β p.2 i + fderiv ℝ ζ p.2 (horizontalSpatialAxis i) = a*α p.2 i) :
    fderiv ℝ (actualBasicTimeChange ζ) p (horizontalProductLift a β i p) =
      horizontalProductLift a α i (actualBasicTimeChange ζ p) := by
  let S := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  let R := ContinuousLinearMap.fst ℝ ℝ SpaceModel
  let Z := (fderiv ℝ ζ p.2).comp S
  have hD : HasFDerivAt (actualBasicTimeChange ζ) ((R+Z).prod S) p :=
    (R.hasFDerivAt.add (hζ.hasFDerivAt.comp p S.hasFDerivAt)).prodMk S.hasFDerivAt
  rw [hD.fderiv]
  exact Prod.ext hCoherence rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalProductBracket_actual
#print axioms EMClassification.Tod4.horizontalCurvature_choiceFree
#print axioms EMClassification.Tod4.actualBasicTimeChange_lift

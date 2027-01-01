import Word17Vectors
import Bind17Check000
import Bind17Check001
import Bind17Check002
import Bind17Check003
import Bind17Check004
import Bind17Check005
import Bind17Check006
import Bind17Check007
import Bind17Check008
import Bind17Check009
import Bind17Check010
import Bind17Check011
import Bind17Check012
import Bind17Check013
import Bind17Check014
import Bind17Check015
import Bind17Check016
import Bind17Check017
import Bind17Check018
import Bind17Check019
import Bind17Check020
import Bind17Check021
import Bind17Check022
import Bind17Check023
import Bind17Check024
import Bind17Check025
import Bind17Check026
import Bind17Check027
import Bind17Check028
import Bind17Check029
import Bind17Check030
import Bind17Check031
import Bind17Check032
import Bind17Check033
import Bind17Check034
import Bind17Check035
import Bind17Check036
import Bind17Check037
import Bind17Check038
import Bind17Check039
import Bind17Check040
import Bind17Check041
import Bind17Check042
import Bind17Check043
import Bind17Check044
import Bind17Check045
import Bind17Check046
import Bind17Check047

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind18_span_07 : ∀ i, 107 ≤ i → i < 215 → word17yVector i = pack17Right (fx17Filled bind17A (dot17Shift i)) := by
  have merge (P : ℕ → Prop) (a b c : ℕ)
      (h : ∀ i, a ≤ i → i < b → P i) (g : ∀ i, b ≤ i → i < c → P i) :
      ∀ i, a ≤ i → i < c → P i := by
    intro i hi hi'
    rcases lt_or_ge i b with e|e
    · exact h i hi e
    exact g i e hi'
  have one (P : ℕ → Prop) (a : ℕ) (h : P a) : ∀ i, a ≤ i → i < a+1 → P i := by
    intro i hi hi'
    have : i = a := by omega
    exact this.symm ▸ h
  let P := fun i : ℕ => word17yVector i = pack17Right (fx17Filled bind17A (dot17Shift i))
  exact
    (merge P 107 161 215
      (merge P 107 134 161
        (merge P 107 120 134
          (merge P 107 113 120
            (merge P 107 110 113
              (merge P 107 108 110
                (one P 107 (by exact (show word17yVector 107 = word17yData107 by decide +kernel).trans (by exact bind17_y_107)))
                (merge P 108 109 110
                  (one P 108 (by exact (show word17yVector 108 = word17yData108 by decide +kernel).trans (by exact bind17_y_108)))
                  (one P 109 (by exact (show word17yVector 109 = word17yData109 by decide +kernel).trans (by exact bind17_y_109)))))
              (merge P 110 111 113
                (one P 110 (by exact (show word17yVector 110 = word17yData110 by decide +kernel).trans (by exact bind17_y_110)))
                (merge P 111 112 113
                  (one P 111 (by exact (show word17yVector 111 = word17yData111 by decide +kernel).trans (by exact bind17_y_111)))
                  (one P 112 (by exact (show word17yVector 112 = word17yData112 by decide +kernel).trans (by exact bind17_y_112))))))
            (merge P 113 116 120
              (merge P 113 114 116
                (one P 113 (by exact (show word17yVector 113 = word17yData113 by decide +kernel).trans (by exact bind17_y_113)))
                (merge P 114 115 116
                  (one P 114 (by exact (show word17yVector 114 = word17yData114 by decide +kernel).trans (by exact bind17_y_114)))
                  (one P 115 (by exact (show word17yVector 115 = word17yData115 by decide +kernel).trans (by exact bind17_y_115)))))
              (merge P 116 118 120
                (merge P 116 117 118
                  (one P 116 (by exact (show word17yVector 116 = word17yData116 by decide +kernel).trans (by exact bind17_y_116)))
                  (one P 117 (by exact (show word17yVector 117 = word17yData117 by decide +kernel).trans (by exact bind17_y_117))))
                (merge P 118 119 120
                  (one P 118 (by exact (show word17yVector 118 = word17yData118 by decide +kernel).trans (by exact bind17_y_118)))
                  (one P 119 (by exact (show word17yVector 119 = word17yData119 by decide +kernel).trans (by exact bind17_y_119)))))))
          (merge P 120 127 134
            (merge P 120 123 127
              (merge P 120 121 123
                (one P 120 (by exact (show word17yVector 120 = word17yData120 by decide +kernel).trans (by exact bind17_y_120)))
                (merge P 121 122 123
                  (one P 121 (by exact (show word17yVector 121 = word17yData121 by decide +kernel).trans (by exact bind17_y_121)))
                  (one P 122 (by exact (show word17yVector 122 = word17yData122 by decide +kernel).trans (by exact bind17_y_122)))))
              (merge P 123 125 127
                (merge P 123 124 125
                  (one P 123 (by exact (show word17yVector 123 = word17yData123 by decide +kernel).trans (by exact bind17_y_123)))
                  (one P 124 (by exact (show word17yVector 124 = word17yData124 by decide +kernel).trans (by exact bind17_y_124))))
                (merge P 125 126 127
                  (one P 125 (by exact (show word17yVector 125 = word17yData125 by decide +kernel).trans (by exact bind17_y_125)))
                  (one P 126 (by exact (show word17yVector 126 = word17yData126 by decide +kernel).trans (by exact bind17_y_126))))))
            (merge P 127 130 134
              (merge P 127 128 130
                (one P 127 (by exact (show word17yVector 127 = word17yData127 by decide +kernel).trans (by exact bind17_y_127)))
                (merge P 128 129 130
                  (one P 128 (by exact (show word17yVector 128 = word17yData128 by decide +kernel).trans (by exact bind17_y_128)))
                  (one P 129 (by exact (show word17yVector 129 = word17yData129 by decide +kernel).trans (by exact bind17_y_129)))))
              (merge P 130 132 134
                (merge P 130 131 132
                  (one P 130 (by exact (show word17yVector 130 = word17yData130 by decide +kernel).trans (by exact bind17_y_130)))
                  (one P 131 (by exact (show word17yVector 131 = word17yData131 by decide +kernel).trans (by exact bind17_y_131))))
                (merge P 132 133 134
                  (one P 132 (by exact (show word17yVector 132 = word17yData132 by decide +kernel).trans (by exact bind17_y_132)))
                  (one P 133 (by exact (show word17yVector 133 = word17yData133 by decide +kernel).trans (by exact bind17_y_133))))))))
        (merge P 134 147 161
          (merge P 134 140 147
            (merge P 134 137 140
              (merge P 134 135 137
                (one P 134 (by exact (show word17yVector 134 = word17yData134 by decide +kernel).trans (by exact bind17_y_134)))
                (merge P 135 136 137
                  (one P 135 (by exact (show word17yVector 135 = word17yData135 by decide +kernel).trans (by exact bind17_y_135)))
                  (one P 136 (by exact (show word17yVector 136 = word17yData136 by decide +kernel).trans (by exact bind17_y_136)))))
              (merge P 137 138 140
                (one P 137 (by exact (show word17yVector 137 = word17yData137 by decide +kernel).trans (by exact bind17_y_137)))
                (merge P 138 139 140
                  (one P 138 (by exact (show word17yVector 138 = word17yData138 by decide +kernel).trans (by exact bind17_y_138)))
                  (one P 139 (by exact (show word17yVector 139 = word17yData139 by decide +kernel).trans (by exact bind17_y_139))))))
            (merge P 140 143 147
              (merge P 140 141 143
                (one P 140 (by exact (show word17yVector 140 = word17yData140 by decide +kernel).trans (by exact bind17_y_140)))
                (merge P 141 142 143
                  (one P 141 (by exact (show word17yVector 141 = word17yData141 by decide +kernel).trans (by exact bind17_y_141)))
                  (one P 142 (by exact (show word17yVector 142 = word17yData142 by decide +kernel).trans (by exact bind17_y_142)))))
              (merge P 143 145 147
                (merge P 143 144 145
                  (one P 143 (by exact (show word17yVector 143 = word17yData143 by decide +kernel).trans (by exact bind17_y_143)))
                  (one P 144 (by exact (show word17yVector 144 = word17yData144 by decide +kernel).trans (by exact bind17_y_144))))
                (merge P 145 146 147
                  (one P 145 (by exact (show word17yVector 145 = word17yData145 by decide +kernel).trans (by exact bind17_y_145)))
                  (one P 146 (by exact (show word17yVector 146 = word17yData146 by decide +kernel).trans (by exact bind17_y_146)))))))
          (merge P 147 154 161
            (merge P 147 150 154
              (merge P 147 148 150
                (one P 147 (by exact (show word17yVector 147 = word17yData147 by decide +kernel).trans (by exact bind17_y_147)))
                (merge P 148 149 150
                  (one P 148 (by exact (show word17yVector 148 = word17yData148 by decide +kernel).trans (by exact bind17_y_148)))
                  (one P 149 (by exact (show word17yVector 149 = word17yData149 by decide +kernel).trans (by exact bind17_y_149)))))
              (merge P 150 152 154
                (merge P 150 151 152
                  (one P 150 (by exact (show word17yVector 150 = word17yData150 by decide +kernel).trans (by exact bind17_y_150)))
                  (one P 151 (by exact (show word17yVector 151 = word17yData151 by decide +kernel).trans (by exact bind17_y_151))))
                (merge P 152 153 154
                  (one P 152 (by exact (show word17yVector 152 = word17yData152 by decide +kernel).trans (by exact bind17_y_152)))
                  (one P 153 (by exact (show word17yVector 153 = word17yData153 by decide +kernel).trans (by exact bind17_y_153))))))
            (merge P 154 157 161
              (merge P 154 155 157
                (one P 154 (by exact (show word17yVector 154 = word17yData154 by decide +kernel).trans (by exact bind17_y_154)))
                (merge P 155 156 157
                  (one P 155 (by exact (show word17yVector 155 = word17yData155 by decide +kernel).trans (by exact bind17_y_155)))
                  (one P 156 (by exact (show word17yVector 156 = word17yData156 by decide +kernel).trans (by exact bind17_y_156)))))
              (merge P 157 159 161
                (merge P 157 158 159
                  (one P 157 (by exact (show word17yVector 157 = word17yData157 by decide +kernel).trans (by exact bind17_y_157)))
                  (one P 158 (by exact (show word17yVector 158 = word17yData158 by decide +kernel).trans (by exact bind17_y_158))))
                (merge P 159 160 161
                  (one P 159 (by exact (show word17yVector 159 = word17yData159 by decide +kernel).trans (by exact bind17_y_159)))
                  (one P 160 (by exact (show word17yVector 160 = word17yData160 by decide +kernel).trans (by exact bind17_y_160)))))))))
      (merge P 161 188 215
        (merge P 161 174 188
          (merge P 161 167 174
            (merge P 161 164 167
              (merge P 161 162 164
                (one P 161 (by exact (show word17yVector 161 = word17yData161 by decide +kernel).trans (by exact bind17_y_161)))
                (merge P 162 163 164
                  (one P 162 (by exact (show word17yVector 162 = word17yData162 by decide +kernel).trans (by exact bind17_y_162)))
                  (one P 163 (by exact (show word17yVector 163 = word17yData163 by decide +kernel).trans (by exact bind17_y_163)))))
              (merge P 164 165 167
                (one P 164 (by exact (show word17yVector 164 = word17yData164 by decide +kernel).trans (by exact bind17_y_164)))
                (merge P 165 166 167
                  (one P 165 (by exact (show word17yVector 165 = word17yData165 by decide +kernel).trans (by exact bind17_y_165)))
                  (one P 166 (by exact (show word17yVector 166 = word17yData166 by decide +kernel).trans (by exact bind17_y_166))))))
            (merge P 167 170 174
              (merge P 167 168 170
                (one P 167 (by exact (show word17yVector 167 = word17yData167 by decide +kernel).trans (by exact bind17_y_167)))
                (merge P 168 169 170
                  (one P 168 (by exact (show word17yVector 168 = word17yData168 by decide +kernel).trans (by exact bind17_y_168)))
                  (one P 169 (by exact (show word17yVector 169 = word17yData169 by decide +kernel).trans (by exact bind17_y_169)))))
              (merge P 170 172 174
                (merge P 170 171 172
                  (one P 170 (by exact (show word17yVector 170 = word17yData170 by decide +kernel).trans (by exact bind17_y_170)))
                  (one P 171 (by exact (show word17yVector 171 = word17yData171 by decide +kernel).trans (by exact bind17_y_171))))
                (merge P 172 173 174
                  (one P 172 (by exact (show word17yVector 172 = word17yData172 by decide +kernel).trans (by exact bind17_y_172)))
                  (one P 173 (by exact (show word17yVector 173 = word17yData173 by decide +kernel).trans (by exact bind17_y_173)))))))
          (merge P 174 181 188
            (merge P 174 177 181
              (merge P 174 175 177
                (one P 174 (by exact (show word17yVector 174 = word17yData174 by decide +kernel).trans (by exact bind17_y_174)))
                (merge P 175 176 177
                  (one P 175 (by exact (show word17yVector 175 = word17yData175 by decide +kernel).trans (by exact bind17_y_175)))
                  (one P 176 (by exact (show word17yVector 176 = word17yData176 by decide +kernel).trans (by exact bind17_y_176)))))
              (merge P 177 179 181
                (merge P 177 178 179
                  (one P 177 (by exact (show word17yVector 177 = word17yData177 by decide +kernel).trans (by exact bind17_y_177)))
                  (one P 178 (by exact (show word17yVector 178 = word17yData178 by decide +kernel).trans (by exact bind17_y_178))))
                (merge P 179 180 181
                  (one P 179 (by exact (show word17yVector 179 = word17yData179 by decide +kernel).trans (by exact bind17_y_179)))
                  (one P 180 (by exact (show word17yVector 180 = word17yData180 by decide +kernel).trans (by exact bind17_y_180))))))
            (merge P 181 184 188
              (merge P 181 182 184
                (one P 181 (by exact (show word17yVector 181 = word17yData181 by decide +kernel).trans (by exact bind17_y_181)))
                (merge P 182 183 184
                  (one P 182 (by exact (show word17yVector 182 = word17yData182 by decide +kernel).trans (by exact bind17_y_182)))
                  (one P 183 (by exact (show word17yVector 183 = word17yData183 by decide +kernel).trans (by exact bind17_y_183)))))
              (merge P 184 186 188
                (merge P 184 185 186
                  (one P 184 (by exact (show word17yVector 184 = word17yData184 by decide +kernel).trans (by exact bind17_y_184)))
                  (one P 185 (by exact (show word17yVector 185 = word17yData185 by decide +kernel).trans (by exact bind17_y_185))))
                (merge P 186 187 188
                  (one P 186 (by exact (show word17yVector 186 = word17yData186 by decide +kernel).trans (by exact bind17_y_186)))
                  (one P 187 (by exact (show word17yVector 187 = word17yData187 by decide +kernel).trans (by exact bind17_y_187))))))))
        (merge P 188 201 215
          (merge P 188 194 201
            (merge P 188 191 194
              (merge P 188 189 191
                (one P 188 (by exact (show word17yVector 188 = word17yData188 by decide +kernel).trans (by exact bind17_y_188)))
                (merge P 189 190 191
                  (one P 189 (by exact (show word17yVector 189 = word17yData189 by decide +kernel).trans (by exact bind17_y_189)))
                  (one P 190 (by exact (show word17yVector 190 = word17yData190 by decide +kernel).trans (by exact bind17_y_190)))))
              (merge P 191 192 194
                (one P 191 (by exact (show word17yVector 191 = word17yData191 by decide +kernel).trans (by exact bind17_y_191)))
                (merge P 192 193 194
                  (one P 192 (by exact (show word17yVector 192 = word17yData192 by decide +kernel).trans (by exact bind17_y_192)))
                  (one P 193 (by exact (show word17yVector 193 = word17yData193 by decide +kernel).trans (by exact bind17_y_193))))))
            (merge P 194 197 201
              (merge P 194 195 197
                (one P 194 (by exact (show word17yVector 194 = word17yData194 by decide +kernel).trans (by exact bind17_y_194)))
                (merge P 195 196 197
                  (one P 195 (by exact (show word17yVector 195 = word17yData195 by decide +kernel).trans (by exact bind17_y_195)))
                  (one P 196 (by exact (show word17yVector 196 = word17yData196 by decide +kernel).trans (by exact bind17_y_196)))))
              (merge P 197 199 201
                (merge P 197 198 199
                  (one P 197 (by exact (show word17yVector 197 = word17yData197 by decide +kernel).trans (by exact bind17_y_197)))
                  (one P 198 (by exact (show word17yVector 198 = word17yData198 by decide +kernel).trans (by exact bind17_y_198))))
                (merge P 199 200 201
                  (one P 199 (by exact (show word17yVector 199 = word17yData199 by decide +kernel).trans (by exact bind17_y_199)))
                  (one P 200 (by exact (show word17yVector 200 = word17yData200 by decide +kernel).trans (by exact bind17_y_200)))))))
          (merge P 201 208 215
            (merge P 201 204 208
              (merge P 201 202 204
                (one P 201 (by exact (show word17yVector 201 = word17yData201 by decide +kernel).trans (by exact bind17_y_201)))
                (merge P 202 203 204
                  (one P 202 (by exact (show word17yVector 202 = word17yData202 by decide +kernel).trans (by exact bind17_y_202)))
                  (one P 203 (by exact (show word17yVector 203 = word17yData203 by decide +kernel).trans (by exact bind17_y_203)))))
              (merge P 204 206 208
                (merge P 204 205 206
                  (one P 204 (by exact (show word17yVector 204 = word17yData204 by decide +kernel).trans (by exact bind17_y_204)))
                  (one P 205 (by exact (show word17yVector 205 = word17yData205 by decide +kernel).trans (by exact bind17_y_205))))
                (merge P 206 207 208
                  (one P 206 (by exact (show word17yVector 206 = word17yData206 by decide +kernel).trans (by exact bind17_y_206)))
                  (one P 207 (by exact (show word17yVector 207 = word17yData207 by decide +kernel).trans (by exact bind17_y_207))))))
            (merge P 208 211 215
              (merge P 208 209 211
                (one P 208 (by exact (show word17yVector 208 = word17yData208 by decide +kernel).trans (by exact bind17_y_208)))
                (merge P 209 210 211
                  (one P 209 (by exact (show word17yVector 209 = word17yData209 by decide +kernel).trans (by exact bind17_y_209)))
                  (one P 210 (by exact (show word17yVector 210 = word17yData210 by decide +kernel).trans (by exact bind17_y_210)))))
              (merge P 211 213 215
                (merge P 211 212 213
                  (one P 211 (by exact (show word17yVector 211 = word17yData211 by decide +kernel).trans (by exact bind17_y_211)))
                  (one P 212 (by exact (show word17yVector 212 = word17yData212 by decide +kernel).trans (by exact bind17_y_212))))
                (merge P 213 214 215
                  (one P 213 (by exact (show word17yVector 213 = word17yData213 by decide +kernel).trans (by exact bind17_y_213)))
                  (one P 214 (by exact (show word17yVector 214 = word17yData214 by decide +kernel).trans (by exact bind17_y_214))))))))))

end Selection
